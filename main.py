# Autor: [Jméno Příjmení]
import csv
import itertools
import json
import multiprocessing as mp
import os
import threading
import time
from datetime import datetime

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_cfg(path):
    with open(path, encoding="utf-8") as f:
        data = json.load(f)
    if not isinstance(data, dict) or not isinstance(data.get("dny"), int) or isinstance(data.get("dny"), bool) or data["dny"] < 1:
        raise ValueError("Chybi kladne cele cislo 'dny'.")
    docs = data.get("lekari")
    if not isinstance(docs, list) or not docs:
        raise ValueError("Pole 'lekari' musi byt neprazdny seznam.")
    names = []
    for d in docs:
        if not isinstance(d, dict) or not isinstance(d.get("jmeno"), str) or not d["jmeno"].strip():
            raise ValueError("Kazdy lekar musi mit textove 'jmeno'.")
        names.append(d["jmeno"])
    if len(names) != len(set(names)):
        raise ValueError("Jmena lekaru se nesmi opakovat.")
    name_set = set(names)
    for d in docs:
        for key in ("nesmi_s", "musi_s", "jen_vikend_s"):
            for ref in d.get(key, ()):
                if ref not in name_set:
                    raise ValueError(f"Neznamy lekar '{ref}' v pravidlu '{key}' u {d['jmeno']}.")
    return data


def is_weekend(cfg, day):
    return (cfg.get("prvni_den", 0) + day - 1) % 7 >= 5


def shift_need(cfg, day, typ):
    key = ("den_" if typ == "D" else "noc_") + ("vikend" if is_weekend(cfg, day) else "vsedni")
    return cfg.get(key, cfg.get("na_smenu", 1))


def week_day_left(cfg, day, typ, sched):
    start = day - ((day - 1) % 7)
    if start + 6 > cfg["dny"]:
        return set(), False
    left = 7 - ((day - 1) % 7) - (1 if typ == "N" else 0)
    end = day if typ == "N" else day - 1
    must = set()
    for i, doc in enumerate(cfg["lekari"]):
        req = doc.get("min_denni_tydne", 0)
        if not req:
            continue
        done = sum(1 for d, t, g in sched if start <= d <= end and t == "D" and i in g)
        miss = req - done
        if miss > left:
            return set(), True
        if typ == "D" and miss == left:
            must.add(i)
    return must, False


def can_work(doc, i, cfg, day, typ, counts, today, prev_night, last_day, streak):
    if i in today or day in doc.get("volno", ()):
        return False
    if doc.get("jen") and doc["jen"] != typ:
        return False
    wk = is_weekend(cfg, day)
    if (doc.get("jen_vikend") and not wk) or (doc.get("jen_vsedni") and wk):
        return False
    for od, do, t in doc.get("jen_rozsah", ()):
        if od <= day <= do and t != typ:
            return False
    if doc.get("max_smen") is not None and counts[i] >= doc["max_smen"]:
        return False
    if typ == "D" and cfg.get("bez_noc_pak_den", False) and i in prev_night:
        return False
    if typ == "N" and doc.get("bez_dvojite_nocni") and i in prev_night:
        return False
    mx = doc.get("max_v_rade")
    if mx is not None and last_day[i] == day - 1 and streak[i] >= mx:
        return False
    return True


def valid_group(cfg, day, group, must):
    docs = cfg["lekari"]
    if not must.issubset(group):
        return False
    for qual, cnt in cfg.get("potreba_kval", {}).items():
        if sum(1 for i in group if qual in docs[i].get("kval", ())) < cnt:
            return False
    names = {docs[i]["jmeno"] for i in group}
    wk = is_weekend(cfg, day)
    for i in group:
        d = docs[i]
        if any(x in names for x in d.get("nesmi_s", ())):
            return False
        req = d.get("musi_s", ())
        if req and not any(x in names for x in req):
            return False
        if not wk and any(x in names for x in d.get("jen_vikend_s", ())):
            return False
    return True


def preflight(cfg):
    for day in range(1, cfg["dny"] + 1):
        need = shift_need(cfg, day, "D") + shift_need(cfg, day, "N")
        avail = sum(
            1 for d in cfg["lekari"]
            if day not in d.get("volno", ())
            and not (d.get("jen_vikend") and not is_weekend(cfg, day))
            and not (d.get("jen_vsedni") and is_weekend(cfg, day))
        )
        if avail < need:
            return f"Den {day}: potreba {need} lekaru, dostupnych jen {avail}."
    return None


def pref_score(cfg, sched):
    docs = cfg["lekari"]
    return sum(1 for _, t, g in sched for i in g if docs[i].get("pref") == t)


def save_csv(cfg, sched, path):
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    names = [d["jmeno"] for d in cfg["lekari"]]
    days_cz = ["Po", "Ut", "St", "Ct", "Pa", "So", "Ne"]
    with open(path, "w", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f, delimiter=";")
        w.writerow(["Den", "Denni (12h)", "Nocni (12h)"])
        for day in range(1, cfg["dny"] + 1):
            dd = ", ".join(names[i] for d, t, g in sched if d == day and t == "D" for i in g)
            nn = ", ".join(names[i] for d, t, g in sched if d == day and t == "N" for i in g)
            wd = days_cz[(cfg.get("prvni_den", 0) + day - 1) % 7]
            w.writerow([f"{day} ({wd})", dd, nn])
        w.writerow([])
        w.writerow(["Lekar", "Denni", "Nocni", "Celkem"])
        for i, n in enumerate(names):
            dc = sum(1 for _, t, g in sched if t == "D" and i in g)
            nc = sum(1 for _, t, g in sched if t == "N" and i in g)
            w.writerow([n, dc, nc, dc + nc])


def log_line(f, wid, msg):
    f.write(f"{datetime.now():%H:%M:%S.%f} [P{wid}] {msg}\n")
    f.flush()


def search(cfg, shifts, idx, sched, counts, today, prev_night, last_day, streak, ctx, nodes, logf):
    run_ev, stop_ev, total, limit, out_q, found_arr, node_arr, _, wid = ctx
    nodes[0] += 1
    if nodes[0] % 256 == 0:
        node_arr[wid] = nodes[0]
        if not run_ev.is_set():
            log_line(logf, wid, "pauza")
            run_ev.wait()
            log_line(logf, wid, "pokracuji")
        if stop_ev.is_set():
            return

    if idx == len(shifts):
        if any(counts[i] < d.get("min_smen", 0) for i, d in enumerate(cfg["lekari"])):
            return
        with total.get_lock():
            if limit and total.value >= limit:
                stop_ev.set()
                return
            total.value += 1
            num = total.value
            if limit and total.value >= limit:
                stop_ev.set()
        found_arr[wid] += 1
        if num <= 50:
            out_q.put(list(sched))
        log_line(logf, wid, f"reseni #{num} {json.dumps(sched)}")
        return

    day, typ, need = shifts[idx]
    cur_today = set() if typ == "D" else today
    rem = cfg["dny"] - day
    for i, d in enumerate(cfg["lekari"]):
        if counts[i] + rem + (0 if i in cur_today else 1) < d.get("min_smen", 0):
            return
    must, imp = week_day_left(cfg, day, typ, sched)
    if imp:
        return

    docs = cfg["lekari"]
    avail = [i for i, d in enumerate(docs) if can_work(d, i, cfg, day, typ, counts, cur_today, prev_night, last_day, streak)]
    for comb in itertools.combinations(avail, need):
        if stop_ev.is_set():
            return
        if not valid_group(cfg, day, comb, must):
            continue
        sched.append((day, typ, comb))
        old_l = [last_day[i] for i in comb]
        old_s = [streak[i] for i in comb]
        for i in comb:
            counts[i] += 1
            streak[i] = streak[i] + 1 if last_day[i] == day - 1 else 1
            last_day[i] = day
        search(cfg, shifts, idx + 1, sched, counts, cur_today | set(comb), set(comb) if typ == "N" else prev_night, last_day, streak, ctx, nodes, logf)
        sched.pop()
        for pos, i in enumerate(comb):
            counts[i] -= 1
            last_day[i] = old_l[pos]
            streak[i] = old_s[pos]


def worker(cfg, shifts, tasks, next_task, log_prefix, ctx):
    run_ev, stop_ev, _, _, _, _, node_arr, task_arr, wid = ctx
    nodes = [0]
    with open(f"{log_prefix}_p{wid}.log", "a", encoding="utf-8") as logf:
        log_line(logf, wid, f"start PID={os.getpid()}")
        while True:
            if not run_ev.is_set():
                log_line(logf, wid, "pauza")
                run_ev.wait()
                log_line(logf, wid, "pokracuji")
            if stop_ev.is_set():
                break
            with next_task.get_lock():
                ti = next_task.value
                next_task.value += 1
            if ti >= len(tasks):
                break
            task_arr[wid] = ti
            comb = tasks[ti]
            day, typ, _ = shifts[0]
            log_line(logf, wid, f"ukol {ti + 1}/{len(tasks)} {comb}")
            n = len(cfg["lekari"])
            counts, last_day, streak = [0] * n, [-1] * n, [0] * n
            for i in comb:
                counts[i], last_day[i], streak[i] = 1, day, 1
            search(cfg, shifts, 1, [(day, typ, comb)], counts, set(comb), set(comb) if typ == "N" else set(), last_day, streak, ctx, nodes, logf)
            node_arr[wid] = nodes[0]
        task_arr[wid] = -1
        log_line(logf, wid, f"konec uzlu={nodes[0]}")


def watch_timeout(sec, run_ev, stop_ev, procs):
    used, last = 0.0, time.monotonic()
    while not stop_ev.is_set() and any(p.is_alive() for p in procs):
        time.sleep(0.1)
        now = time.monotonic()
        if run_ev.is_set():
            used += now - last
        last = now
        if used >= sec:
            stop_ev.set()


def drain(out_q, saved):
    while out_q is not None:
        try:
            saved.append(out_q.get_nowait())
        except Exception:
            break


def stop_all(procs, run_ev, stop_ev, out_q, saved):
    stop_ev.set()
    run_ev.set()
    drain(out_q, saved)
    for p in procs:
        p.join(timeout=1.5)
        if p.is_alive():
            p.terminate()
            p.join()
    drain(out_q, saved)


def main():
    os.makedirs(os.path.join(ROOT, "logs"), exist_ok=True)
    cfg, run_cfg, tasks, saved, procs = None, None, [], [], []
    mode, limit, timeout_s, n_workers = "ALL", 0, 0.0, mp.cpu_count()
    run_ev, stop_ev = mp.Event(), mp.Event()
    total = mp.Value("i", 0)
    out_q, found_arr, node_arr, task_arr, t0 = None, [], [], [], 0.0

    print("Prikazy: load <json> | mode ALL / LIMIT N / TIMEOUT X | workers N | start | status | pause | resume | restart | export [csv] | exit")
    while True:
        try:
            parts = input("> ").strip().split()
        except (EOFError, KeyboardInterrupt):
            parts = ["exit"]
        if not parts:
            continue
        cmd = parts[0].lower()

        if cmd == "load" and len(parts) >= 2:
            path = parts[1] if os.path.isabs(parts[1]) else os.path.join(ROOT, parts[1])
            try:
                new_cfg = load_cfg(path)
                cfg = new_cfg
                print(f"Nacteno: {cfg.get('nazev', path)} ({cfg['dny']} dnu, {len(cfg['lekari'])} lekaru)")
            except Exception as e:
                print(f"Chyba: {e}")

        elif cmd == "mode" and len(parts) >= 2:
            m = parts[1].upper()
            try:
                if m == "ALL":
                    mode, limit, timeout_s = "ALL", 0, 0.0
                elif m == "LIMIT" and len(parts) >= 3:
                    mode, limit, timeout_s = "LIMIT", max(1, int(parts[2])), 0.0
                elif m == "TIMEOUT" and len(parts) >= 3:
                    mode, limit, timeout_s = "TIMEOUT", 0, max(0.1, float(parts[2]))
                else:
                    raise ValueError
                print(f"Rezim: {mode}" + (f" {limit}" if limit else f" {timeout_s}s" if timeout_s else ""))
            except ValueError:
                print("Pouziti: mode ALL | mode LIMIT N | mode TIMEOUT X")

        elif cmd == "workers" and len(parts) >= 2:
            try:
                n_workers = max(1, int(parts[1]))
                print(f"Procesu: {n_workers}")
            except ValueError:
                print("Neplatny pocet.")

        elif cmd in ("start", "restart"):
            if cmd == "start" and any(p.is_alive() for p in procs):
                print("Uz bezi, pouzij restart nebo pause.")
                continue
            if cfg is None:
                default = os.path.join(ROOT, "config", "vo1.json")
                try:
                    cfg = load_cfg(default)
                except Exception as e:
                    print(f"Nejprve pouzij load <soubor.json> ({e})")
                    continue
            stop_all(procs, run_ev, stop_ev, out_q, saved)
            saved, procs, run_cfg, out_q, total.value, t0 = [], [], None, None, 0, 0.0
            issue = preflight(cfg)
            if issue:
                print(f"Neresitelne (predbezna kontrola): {issue}")
                continue
            shifts = [(d, t, shift_need(cfg, d, t)) for d in range(1, cfg["dny"] + 1) for t in ("D", "N")]
            d0, t0_s, need0 = shifts[0]
            must0, imp0 = week_day_left(cfg, d0, t0_s, [])
            n = len(cfg["lekari"])
            av0 = [i for i, d in enumerate(cfg["lekari"]) if can_work(d, i, cfg, d0, t0_s, [0] * n, set(), set(), [-1] * n, [0] * n)]
            tasks = [c for c in itertools.combinations(av0, need0) if valid_group(cfg, d0, c, must0)] if not imp0 else []
            if not tasks:
                print("0 reseni (nelze obsadit prvni smenu).")
                continue
            run_cfg = cfg
            run_ev, stop_ev = mp.Event(), mp.Event()
            run_ev.set()
            next_task = mp.Value("i", 0)
            found_arr = mp.Array("i", n_workers, lock=False)
            node_arr = mp.Array("i", n_workers, lock=False)
            task_arr = mp.Array("i", [-1] * n_workers, lock=False)
            out_q = mp.Queue()
            log_prefix = os.path.join(ROOT, "logs", f"beh_{datetime.now():%Y%m%d_%H%M%S}_{os.getpid()}")
            procs = []
            for i in range(n_workers):
                ctx = (run_ev, stop_ev, total, limit, out_q, found_arr, node_arr, task_arr, i)
                p = mp.Process(target=worker, args=(run_cfg, shifts, tasks, next_task, log_prefix, ctx))
                p.start()
                procs.append(p)
            t0 = time.monotonic()
            if timeout_s:
                threading.Thread(target=watch_timeout, args=(timeout_s, run_ev, stop_ev, procs), daemon=True).start()
            print(f"Spusteno: {n_workers} procesu, {len(tasks)} ukolu, logy: {log_prefix}_p*.log")

        elif cmd == "status":
            drain(out_q, saved)
            alive = sum(1 for p in procs if p.is_alive())
            stav = "PAUZA" if (alive and not run_ev.is_set()) else ("BEZI" if alive else ("HOTOVO" if procs else "NEZACATO"))
            elapsed = time.monotonic() - t0 if t0 else 0.0
            nazev = run_cfg.get("nazev", "") if run_cfg else ""
            print(f"Stav: {stav} ({nazev}) | Cas: {elapsed:.1f}s | Nalezeno: {total.value}")
            for i, p in enumerate(procs):
                ti = task_arr[i]
                if p.is_alive() and not run_ev.is_set():
                    info = "pauza"
                elif run_cfg and p.is_alive() and 0 <= ti < len(tasks):
                    lidi = ",".join(run_cfg["lekari"][x]["jmeno"] for x in tasks[ti])
                    info = f"ukol {ti + 1}/{len(tasks)} ({lidi})"
                else:
                    info = "ceka" if p.is_alive() else "hotovo"
                print(f"  P{i} (PID {p.pid}): {info} | nalezeno={found_arr[i]} | uzly={node_arr[i]}")

        elif cmd == "pause":
            run_ev.clear()
            print("Pozastaveno.")

        elif cmd == "resume":
            run_ev.set()
            print("Obnoveno.")

        elif cmd == "export":
            drain(out_q, saved)
            if not saved or run_cfg is None:
                print("Zadne reseni k exportu.")
                continue
            best = max(saved, key=lambda s: pref_score(run_cfg, s))
            out = parts[1] if len(parts) >= 2 else os.path.join(ROOT, "logs", "rozpis.csv")
            save_csv(run_cfg, best, out)
            print(f"Ulozeno do {out} (splnenych preferenci: {pref_score(run_cfg, best)})")

        elif cmd == "exit":
            stop_all(procs, run_ev, stop_ev, out_q, saved)
            print("Ukonceno.")
            break

        else:
            print("Neznamy prikaz.")


if __name__ == "__main__":
    main()