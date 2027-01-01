#!/usr/bin/env python3
"""Writes data/measured.tsv from the log of a replay:  python3 -I tools/write_measured.py OUT
Columns: wall seconds and peak anonymous memory (MB) of the build and of leanchecker, and the SHA-256 of the object. Where a module was not checked, check_mb repeats build_mb, for scheduling."""
import json, sys
from pathlib import Path
HERE = Path(__file__).resolve().parents[1]; L = {"build": {}, "check": {}}
for l in (Path(sys.argv[1]) / "log.jsonl").read_text().splitlines():
    e = json.loads(l); L[e["phase"]][e["module"]] = e
rows = [(m, e["seconds"], e["mb"], L["check"].get(m, {}).get("seconds", ""), L["check"].get(m, {}).get("mb", e["mb"]), e["object"]) for m, e in sorted(L["build"].items())]
(HERE / "data/measured.tsv").write_text("module\tbuild_s\tbuild_mb\tcheck_s\tcheck_mb\tobject_sha256\n" + "".join("\t".join(map(str, r)) + "\n" for r in rows))
print(len(rows), len(L["check"]))
