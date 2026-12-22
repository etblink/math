"""Run one command under a wall-time limit and a 4 GiB RSS watchdog over its process tree; append a JSON record.
Usage: watch_run.py LOG_JSON LABEL TIMEOUT_S CWD -- cmd..."""
import sys, os, json, time, subprocess, signal
log, label, tmax, cwd = sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4]; cmd = sys.argv[6:]
LIMIT = 4 * 1024 ** 3
def tree_rss(pid):
    tot = 0; st = [pid]
    while st:
        p = st.pop()
        try:
            for line in open(f"/proc/{p}/status"):
                if line.startswith("VmRSS:"): tot += int(line.split()[1]) * 1024
            st += [int(c) for c in open(f"/proc/{p}/task/{p}/children").read().split()]
        except OSError: pass
    return tot
t0 = time.time(); pr = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
peak = 0; killed = None
while pr.poll() is None:
    r = tree_rss(pr.pid); peak = max(peak, r)
    if r > LIMIT: killed = "rss>4GiB"
    if time.time() - t0 > tmax: killed = "timeout"
    if killed: os.killpg(pr.pid, signal.SIGKILL); break
    time.sleep(0.1)
out = pr.communicate()[0].decode(errors="replace")
rec = {"label": label, "seconds": round(time.time() - t0, 1), "peak_rss_mb": round(peak / 2**20), "exit": pr.returncode, "killed": killed,
       "tail": "\n".join(l for l in out.splitlines() if "local changes" not in l)[-1500:]}
recs = json.load(open(log)) if os.path.exists(log) else []
recs.append(rec); json.dump(recs, open(log, "w"), indent=1)
print(json.dumps({k: v for k, v in rec.items() if k != "tail"})); print(rec["tail"][-800:])
