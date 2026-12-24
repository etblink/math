#!/usr/bin/env python3
"""Snapshot GitHub Actions run and artifact metadata. Read-only (GET requests through `gh api`).

Provider metadata is not scientific qualification. Usage: collect_provider.py SINCE_DATE OUT_DIR
"""
import concurrent.futures as cf
import datetime
import json
import subprocess
import sys
from pathlib import Path

REPO = "etblink/math"
since, out = sys.argv[1], Path(sys.argv[2])


def api(path):
    r = subprocess.run(["gh", "api", path], capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(f"{path}: {r.stderr.strip()[:300]}")
    return json.loads(r.stdout)


runs, page = {}, 1
while True:
    d = api(f"repos/{REPO}/actions/runs?per_page=100&page={page}&created=%3E%3D{since}")
    for r in d["workflow_runs"]:
        runs[r["id"]] = r
    if len(d["workflow_runs"]) < 100:
        break
    page += 1
if len(runs) != d["total_count"]:
    raise SystemExit(f"pagination drift: {len(runs)} != {d['total_count']}")
stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
cols = ["id", "workflow_id", "name", "path", "status", "conclusion", "head_sha", "head_branch",
        "run_attempt", "event", "created_at", "updated_at"]
rows = [[r[c] for c in cols] for _, r in sorted(runs.items())]


def artifacts(i):
    got, p = [], 1
    while True:
        d = api(f"repos/{REPO}/actions/runs/{i}/artifacts?per_page=100&page={p}")
        got += d["artifacts"]
        if len(d["artifacts"]) < 100:
            return i, got
        p += 1


acols = ["run_id", "id", "name", "size_in_bytes", "digest", "expired", "expires_at"]
arows = []
with cf.ThreadPoolExecutor(8) as ex:
    for i, got in ex.map(artifacts, [i for i, r in sorted(runs.items()) if "roadmap consistency" not in r["name"]]):
        arows += [[i, *[a[c] for c in acols[1:]]] for a in got]


def dump(name, scope, columns, rows):
    body = ",\n".join("  " + json.dumps(r, separators=(",", ":")) for r in rows)
    head = json.dumps({"scope": scope, "repository": REPO, "collected_at": stamp, "since": since, "columns": columns})
    (out / name).write_text(head[:-1] + ', "rows": [\n' + body + "\n]}\n")
    print(name, len(rows))


dump("PROVIDER_RUNS_SINCE_2026_11_27.json",
     "Provider run metadata only, not scientific qualification. Overlaps the November 28 shards by one day.", cols, rows)
dump("PROVIDER_ARTIFACTS_SINCE_2026_11_27.json",
     "Provider artifact listings for non-administrative runs. An empty listing is not evidence that no artifact ever existed.", acols, arows)
