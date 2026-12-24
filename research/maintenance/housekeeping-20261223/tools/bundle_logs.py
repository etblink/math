#!/usr/bin/env python3
"""Bundle job logs that have no other copy in the repository into one tar.xz, with a per-log SHA-256 index.

A log counts as already kept if a committed log or text file carries its run ID or job ID in the file name, or if the run's digest-matched
original ZIP is committed. Usage: bundle_logs.py DATA_DIR SCRATCH_DIR OUT_DIR NAME
"""
import csv
import hashlib
import io
import json
import re
import subprocess
import sys
import tarfile
from pathlib import Path

data, scratch, out, name = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4]
ROOT = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
files = subprocess.check_output(["git", "ls-files", "research", "contributions"], cwd=ROOT, text=True).split("\n")
named = {t for f in files if f.endswith((".log", ".gz", ".txt")) for t in re.findall(r"\d{11,12}", Path(f).name)}
zips = {hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in files if p.endswith(".zip")}
arts = json.loads((data / "PROVIDER_ARTIFACTS_SINCE_2026_11_27.json").read_text())
zipped = {r[0] for r in arts["rows"] if (r[4] or "")[7:] in zips}
prov = json.loads((data / "PROVIDER_RUNS_SINCE_2026_11_27.json").read_text())
meta = {r[0]: dict(zip(prov["columns"], r)) for r in prov["rows"]}
TOKEN = re.compile(rb"gh[opsu]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|AKIA[0-9A-Z]{16}|-----BEGIN [A-Z ]*PRIVATE KEY")
rows, kept = [], []
for p in sorted(scratch.glob("*.log")):
    run, job = p.stem.split("-")
    if int(run) not in meta or int(run) in zipped or run in named or job in named:
        continue
    b = p.read_bytes()
    if TOKEN.search(b):
        raise SystemExit("token-shaped string in " + p.name)
    m = meta[int(run)]
    kept.append((p.name, b))
    rows.append([run, job, m["conclusion"], m["head_sha"], m["created_at"], m["name"], len(b), hashlib.sha256(b).hexdigest(), p.name])
out.mkdir(parents=True, exist_ok=True)
with tarfile.open(out / f"{name}.tar.xz", "w:xz", preset=9) as t:
    for n, b in kept:
        i = tarfile.TarInfo(n)
        i.size = len(b)
        t.addfile(i, io.BytesIO(b))
with open(out / f"{name}.tsv", "w", newline="") as f:
    w = csv.writer(f, delimiter="\t", lineterminator="\n")
    w.writerow(["run", "job", "conclusion", "tested_commit", "created_at", "workflow", "bytes", "sha256", "member"])
    w.writerows(rows)
print(name, len(rows), "logs", sum(r[6] for r in rows) / 1e6, "MB raw,", (out / f"{name}.tar.xz").stat().st_size / 1e6, "MB", hashlib.sha256((out / f"{name}.tar.xz").read_bytes()).hexdigest())
