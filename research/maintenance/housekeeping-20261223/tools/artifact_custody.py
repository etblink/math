#!/usr/bin/env python3
"""Which original artifacts of accepted runs survive only at the provider, and until when.

Matches provider SHA-256 digests against every ZIP in the working tree. Job logs kept in the repository are counted separately,
because a decoded log carries the axiom reports even when the ZIP is lost. Usage: artifact_custody.py DATA_DIR
"""
import collections
import hashlib
import json
import subprocess
import sys
from pathlib import Path

data = Path(sys.argv[1])
ROOT = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
files = subprocess.check_output(["git", "ls-files", "research", "contributions"], cwd=ROOT, text=True).split("\n")
zips = {hashlib.sha256((ROOT / p).read_bytes()).hexdigest(): p for p in files if p.endswith(".zip")}
logs = [p for p in files if p.endswith((".log", ".log.gz", ".txt"))]
arts = json.loads((data / "PROVIDER_ARTIFACTS_SINCE_2026_11_27.json").read_text())
by_run = collections.defaultdict(list)
for row in arts["rows"]:
    a = dict(zip(arts["columns"], row))
    by_run[a["run_id"]].append(a)
ledger = json.loads((data / "QUALIFICATION_LEDGER.json").read_text())["rows"]
collected = {r[0] for r in arts["rows"]}
runs = {row[0] for row in json.loads((data / "PROVIDER_RUNS_SINCE_2026_11_27.json").read_text())["rows"]}
rows = []
for x in ledger:
    if x["run"] not in runs:
        continue
    text = (ROOT / x["receipt"]).read_text()
    kept_logs = [p for p in logs if str(x["run"]) in p] or [p for p in logs if Path(p).name in text]
    a = by_run.get(x["run"], [])
    rows.append({"run": x["run"], "receipt": x["receipt"], "artifacts": len(a), "bytes": sum(i["size_in_bytes"] for i in a),
                 "kept_zips": [zips[i["digest"][7:]] for i in a if i["digest"] and i["digest"][7:] in zips],
                 "expired": sum(i["expired"] for i in a), "first_expiry": min((i["expires_at"] for i in a), default=None),
                 "log_kept": kept_logs[:3], "private_library_link": "chatgpt.com/library" in text})
rows.sort(key=lambda r: (r["first_expiry"] or "9"))
lost = [r for r in rows if not r["kept_zips"] and not r["log_kept"]]
(data / "ARTIFACT_CUSTODY.json").write_text(json.dumps({"scope": __doc__.split("Usage")[0].strip(), "collected_at": arts["collected_at"], "rows": rows}, indent=0) + "\n")
print("accepted runs since 2026-11-27", len(rows), "| ZIP kept", sum(bool(r["kept_zips"]) for r in rows), "| log kept", sum(bool(r["log_kept"]) for r in rows),
      "| neither", len(lost), "| private library link", sum(r["private_library_link"] for r in rows), "| artifacts all expired", sum(r["artifacts"] > 0 and r["expired"] == r["artifacts"] for r in rows))
print("private link and no ZIP/log here", sum(r["private_library_link"] and not r["kept_zips"] and not r["log_kept"] for r in rows))
c = collections.Counter((r["first_expiry"] or "none")[:10] for r in lost)
for k, v in sorted(c.items()):
    print(k, v)
