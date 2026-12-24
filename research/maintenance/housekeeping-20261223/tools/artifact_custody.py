#!/usr/bin/env python3
"""Which original artifacts of accepted runs survive only at the provider, and until when.

Matches provider SHA-256 digests against every ZIP in the working tree and on the two retained evidence branches. Job logs kept in the repository are counted separately,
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
def archived_zips():
    """SHA-256 -> path of every ZIP on the two retained evidence branches (needs those refs fetched)."""
    found, blobs = {}, {}
    for ref in ("origin/archive/pre-gc-evidence-20261128", "origin/archive/pre-consolidation-research-20261128"):
        for line in subprocess.check_output(["git", "ls-tree", "-r", ref], cwd=ROOT, text=True).splitlines():
            meta, path = line.split("\t")
            if path.endswith(".zip"):
                blobs.setdefault(meta.split()[2], f"{ref.removeprefix('origin/')}:{path}")
    for h, where in blobs.items():
        b = subprocess.run(["git", "cat-file", "blob", h], cwd=ROOT, capture_output=True, check=True).stdout
        found[hashlib.sha256(b).hexdigest()] = where
    return found


files = subprocess.check_output(["git", "ls-files", "research", "contributions"], cwd=ROOT, text=True).split("\n")
vault = archived_zips()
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
                 "archive_branch_zips": [vault[i["digest"][7:]] for i in a if i["digest"] and i["digest"][7:] in vault and i["digest"][7:] not in zips],
                 "expired": sum(i["expired"] for i in a), "first_expiry": min((i["expires_at"] for i in a), default=None),
                 "log_kept": kept_logs[:3], "private_library_link": "chatgpt.com/library" in text})
rows.sort(key=lambda r: (r["first_expiry"] or "9"))
lost = [r for r in rows if not r["kept_zips"] and not r["archive_branch_zips"] and not r["log_kept"]]
(data / "ARTIFACT_CUSTODY.json").write_text(json.dumps({"scope": __doc__.split("Usage")[0].strip(), "collected_at": arts["collected_at"], "rows": rows}, indent=0) + "\n")
print("accepted runs since 2026-11-27", len(rows), "| ZIP kept", sum(bool(r["kept_zips"]) for r in rows), "| ZIP on archive branch only", sum(bool(r["archive_branch_zips"]) for r in rows), "| log kept", sum(bool(r["log_kept"]) for r in rows),
      "| neither", len(lost), "| private library link", sum(r["private_library_link"] for r in rows), "| artifacts all expired", sum(r["artifacts"] > 0 and r["expired"] == r["artifacts"] for r in rows))
provider_only = [r for r in rows if not r["kept_zips"] and not r["archive_branch_zips"] and r["first_expiry"]]
print("ZIP at the provider only", len(provider_only), "| expiring before 2026-12-30", sum(r["first_expiry"] < "2026-12-30" for r in provider_only))
c = collections.Counter((r["first_expiry"] or "none")[:10] for r in lost)
for k, v in sorted(c.items()):
    print(k, v)
