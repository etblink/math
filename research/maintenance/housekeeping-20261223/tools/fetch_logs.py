#!/usr/bin/env python3
"""Download decoded job logs of ledger runs (read-only API GETs) into a scratch directory outside the repository.

Usage: fetch_logs.py DATA_DIR SCRATCH_DIR
"""
import concurrent.futures as cf
import json
import subprocess
import sys
from pathlib import Path

data, scratch = Path(sys.argv[1]), Path(sys.argv[2])
scratch.mkdir(parents=True, exist_ok=True)
runs = [(x["run"], x["attempt"]) for x in json.loads((data / "QUALIFICATION_LEDGER.json").read_text())["rows"]]
# Successful runs without an acceptance record of their own, except runs nobody has assessed yet.
UNASSESSED = {51503355189}  # CLA1, pending with the Project Lead
runs += [(x["run"], 1) for x in json.loads((data / "SUCCESS_RUNS_WITHOUT_ACCEPTANCE_RECORD.json").read_text())["rows"] if x["run"] not in UNASSESSED]


def gh(*a):
    for _ in range(3):
        r = subprocess.run(["gh", "api", *a], capture_output=True)
        if r.returncode == 0:
            return r.stdout
    return None


def one(rec):
    run, attempt = rec
    got = []
    raw = gh(f"repos/etblink/math/actions/runs/{run}/jobs?per_page=100")
    if raw is None:
        return run, None
    for j in json.loads(raw)["jobs"]:
        p = scratch / f"{run}-{j['id']}.log"
        if not p.exists() and j["conclusion"] != "skipped":
            b = gh(f"repos/etblink/math/actions/jobs/{j['id']}/logs")
            if b is not None:
                p.write_bytes(b)
        got.append({"job": j["id"], "name": j["name"], "conclusion": j["conclusion"], "log": p.exists()})
    return run, got


with cf.ThreadPoolExecutor(10) as ex:
    res = dict(ex.map(one, runs))
(scratch / "jobs.json").write_text(json.dumps(res))
print("runs", len(res), "without job list", sum(v is None for v in res.values()), "jobs", sum(len(v or []) for v in res.values()),
      "logs", sum(j["log"] for v in res.values() for j in (v or [])))
