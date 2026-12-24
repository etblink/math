#!/usr/bin/env python3
"""Save the original run ZIPs that exist only at GitHub, and check each SHA-256. Needs Python 3 and a signed-in GitHub CLI (`gh auth status`).

Usage, from a checkout (on Windows write `python` for `python3`):  python3 research/maintenance/housekeeping-20261223/tools/download_zips.py [--large] [OUT_DIR]
Without --large: the 222 small ZIPs (22 MB). With --large: the other 39 (6.8 GB, mostly compiled donor archives). Default OUT_DIR is ~/bfss-run-zips.
Soonest expiry first. Safe to interrupt and run again: verified files are skipped. It only reads from GitHub.
"""
import hashlib
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
args = [a for a in sys.argv[1:] if a != "--large"]
LIST = "LARGE_ARTIFACTS_TO_DOWNLOAD.tsv" if "--large" in sys.argv else "ARTIFACTS_TO_DOWNLOAD.tsv"
OUT = Path(args[0] if args else "~/bfss-run-zips").expanduser()
rows = [l.split("\t") for l in (HERE.parent / "data" / LIST).read_text(encoding="utf-8").splitlines() if l and not l.startswith("#")][1:]
jobs = [(r[1], r[2], r[4].removeprefix("sha256:")) for r in sorted(rows)]


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while block := f.read(1 << 20):
            h.update(block)
    return h.hexdigest()


OUT.mkdir(parents=True, exist_ok=True)
failed = []
for k, (run, art, digest) in enumerate(jobs, 1):
    path = OUT / f"{run}-{art}.zip"
    ok = path.exists() and sha256(path) == digest
    if not ok:
        part = path.with_suffix(".part")
        with open(part, "wb") as f:
            r = subprocess.run(["gh", "api", f"repos/etblink/math/actions/artifacts/{art}/zip"], stdout=f, stderr=subprocess.PIPE)
        ok = r.returncode == 0 and sha256(part) == digest
        if ok:
            part.replace(path)
        else:
            part.unlink()
            failed.append((run, art, r.stderr.decode(errors="replace").strip()[:120] or "checksum differs"))
    print(f"{k}/{len(jobs)} run {run} {'ok' if ok else 'FAILED'}", flush=True)
print(f"{len(jobs) - len(failed)} of {len(jobs)} saved and verified in {OUT}")
for f in failed:
    print("FAILED", *f)
sys.exit(bool(failed))
