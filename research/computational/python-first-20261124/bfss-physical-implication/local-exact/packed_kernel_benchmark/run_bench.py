"""Run benchmark files sequentially under a wall-time budget and a 4 GiB RSS watchdog (process tree).
Records wall seconds, peak RSS, exit code for `lean -o` (elaboration incl. kernel) and `leanchecker`
(kernel replay). Usage: run_bench.py SRC_DIR OUT_JSON BUDGET_SECONDS name1 name2 ..."""
import sys, os, json, time, subprocess, signal
SRC, OUTJ, BUDGET = sys.argv[1], sys.argv[2], float(sys.argv[3]); names = sys.argv[4:]
LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/")
LIMIT = 4 * 1024 ** 3
res = json.load(open(OUTJ)) if os.path.exists(OUTJ) else {"runs": {}, "spent_seconds": 0.0}
def tree_rss(pid):
    tot = 0; stack = [pid]
    while stack:
        p = stack.pop()
        try:
            with open(f"/proc/{p}/status") as f:
                for line in f:
                    if line.startswith("VmRSS:"): tot += int(line.split()[1]) * 1024
            with open(f"/proc/{p}/task/{p}/children") as f: stack += [int(c) for c in f.read().split()]
        except OSError: pass
    return tot
def run(cmd, env, tmax):
    t0 = time.time(); pr = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env, cwd=SRC, start_new_session=True)
    peak = 0; killed = None
    while pr.poll() is None:
        r = tree_rss(pr.pid); peak = max(peak, r)
        if r > LIMIT: killed = "rss>4GiB"
        if time.time() - t0 > tmax: killed = "timeout"
        if killed: os.killpg(pr.pid, signal.SIGKILL); break
        time.sleep(0.1)
    out = pr.communicate()[0].decode(errors="replace")
    return {"seconds": round(time.time() - t0, 2), "peak_rss_mb": round(peak / 2**20), "exit": pr.returncode, "killed": killed, "tail": out[-600:]}
env = dict(os.environ, LEAN_PATH=SRC, PATH=LEAN + ":" + os.environ.get("PATH", ""))
for nm in names:
    left = BUDGET - res["spent_seconds"]
    if left < 5: res["runs"][nm] = {"skipped": "budget exhausted"}; continue
    e = run([LEAN + "lean", "-o", f"{nm}.olean", f"{nm}.lean"], env, min(left, 300))
    res["spent_seconds"] += e["seconds"]; r = {"elab": e}
    if e["exit"] == 0 and not e["killed"]:
        left = BUDGET - res["spent_seconds"]
        k = run([LEAN + "leanchecker", nm], env, min(left, 300)) if left > 5 else {"skipped": "budget"}
        res["spent_seconds"] += k.get("seconds", 0); r["replay"] = k
    res["runs"][nm] = r
    print(nm, json.dumps({a: {kk: vv for kk, vv in b.items() if kk != "tail"} for a, b in r.items()}), f"spent={res['spent_seconds']:.0f}", flush=True)
    json.dump(res, open(OUTJ, "w"), indent=1)
