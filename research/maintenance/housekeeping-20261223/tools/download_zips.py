#!/usr/bin/env python3
"""Save the original run ZIPs that exist only at GitHub, and check each SHA-256. Needs Python 3 and a signed-in GitHub CLI (`gh auth status`).

Usage, from a checkout:  python3 research/maintenance/housekeeping-20261223/tools/download_zips.py [OUT_DIR]
Default OUT_DIR is ~/bfss-run-zips. Soonest expiry first. The list includes the five receipts whose axiom reports are only in the ZIP. Safe to run again: verified files are skipped. It only reads from GitHub.
"""
import hashlib
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1] if len(sys.argv) > 1 else "~/bfss-run-zips").expanduser()
rows = [l.split("\t") for l in (HERE.parent / "data/ARTIFACTS_TO_DOWNLOAD.tsv").read_text().splitlines() if l and not l.startswith("#")][1:]
jobs = [(r[1], r[2], r[4].removeprefix("sha256:")) for r in sorted(rows)]

def gh(*args):
    return subprocess.run(["gh", "api", *args], capture_output=True)


OUT.mkdir(parents=True, exist_ok=True)
failed = []
for k, (run, art, digest) in enumerate(jobs, 1):
    path = OUT / f"{run}-{art}.zip"
    ok = path.exists() and hashlib.sha256(path.read_bytes()).hexdigest() == digest
    if not ok:
        r = gh(f"repos/etblink/math/actions/artifacts/{art}/zip")
        ok = r.returncode == 0 and hashlib.sha256(r.stdout).hexdigest() == digest
        if ok:
            path.write_bytes(r.stdout)
        else:
            failed.append((run, art, r.stderr.decode(errors="replace").strip()[:120] or "checksum differs"))
    print(f"{k}/{len(jobs)} run {run} {'ok' if ok else 'FAILED'}", flush=True)
print(f"{len(jobs) - len(failed)} of {len(jobs)} saved and verified in {OUT}")
for f in failed:
    print("FAILED", *f)
sys.exit(bool(failed))
