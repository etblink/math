#!/usr/bin/env python3
"""Compile a verified batch in dependency waves with two bounded workers.

Every module is checked from source in the same pinned Lean environment.
No compiled proof artifact is imported from a different runner.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess


def now():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--lean", type=Path, required=True)
    p.add_argument("--evidence", type=Path, required=True)
    a = p.parse_args()
    lean, e = a.lean.resolve(), a.evidence.resolve()
    gen = e/"generated"
    manifest = json.loads((gen/"manifest.json").read_text())
    paths = (e/"generated-module-order.txt").read_text().splitlines()
    assert paths == [m["path"] for m in manifest["modules"]]
    assert len(paths) == len(set(paths)) == 48
    assert len({Path(s).stem for s in paths}) == len(paths)
    by_module = {s[:-5].replace("/", "."): s for s in paths}
    def phase(s):
        n = Path(s).stem
        if re.fullmatch(r"Source\d{3}", n):
            return 0
        if re.fullmatch(r"P\dB\d{3}Rows[0-5]", n):
            return 1
        if re.fullmatch(r"P\dB\d{3}All", n):
            return 2
        if re.fullmatch(r"P\dB\d{3}Audit", n):
            return 3
        raise ValueError(s)
    # All generated imports must be in an earlier wave and in the manifest.
    for m in manifest["modules"]:
        s = m["path"]
        raw = (gen/s).read_bytes()
        assert raw == (lean/s).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == m["sha256"]
        for imp in re.findall(r"(?m)^import (\S+)$", raw.decode()):
            if ".Fixed52Generated." in imp:
                assert imp in by_module and phase(by_module[imp]) < phase(s), (s, imp)

    def compile_one(s):
        n = Path(s).stem
        o = ".lake/build/lib/lean/"+s[:-5]+".olean"
        out = lean/o
        assert not out.exists(), o
        out.parent.mkdir(parents=True, exist_ok=True)
        start = now()
        log = e/f"generated-{n}.log"
        cmd = ["timeout", "--kill-after=10s", "150s", "stdbuf", "-oL", "-eL",
               "lake", "env", "lean", "-R", ".", "-DElab.async=false",
               "-DautoImplicit=false", "-DwarningAsError=true", "-o", o, s]
        with log.open("wb") as f:
            status = subprocess.run(cmd, cwd=lean, stdout=f, stderr=subprocess.STDOUT).returncode
        end = now()
        receipt = None
        if status == 0:
            assert out.is_file() and out.stat().st_size > 0, o
            receipt = hashlib.sha256(out.read_bytes()).hexdigest()+"  "+o
        records = (f"module={n} start={start}", f"module={n} exit={status} end={end}")
        print(records[0], flush=True)
        print(records[1], flush=True)
        if status:
            print(log.read_text(errors="replace")[-12000:], flush=True)
        return s, status, records, receipt

    results = {}
    status_path = e/"generated-status.txt"
    # Serialize receipts in manifest order even when actual completion order differs.
    def write_receipts(complete):
        lines = [line for s in paths if s in results for line in results[s][1]]
        if complete:
            lines.append("BFSS_FIXED52_AB_GENERATED_MODULES_READY")
        status_path.write_text("\n".join(lines)+"\n")
        receipts = [results[s][2] for s in paths if s in results and results[s][2]]
        (e/"generated-olean-sha256.txt").write_text("\n".join(receipts)+"\n")

    with ThreadPoolExecutor(max_workers=2) as pool:
        for w in range(4):
            batch = [s for s in paths if phase(s) == w]
            assert len(batch) == [16,24,4,4][w]
            print(f"wave={w} modules={len(batch)} workers=2 start={now()}", flush=True)
            for s, status, rec, digest in pool.map(compile_one, batch):
                results[s] = (status, rec, digest)
                write_receipts(False)
            assert all(results[s][0] == 0 for s in batch), f"wave {w} failed"
            print(f"wave={w} end={now()}", flush=True)
    assert set(results) == set(paths)
    write_receipts(True)


if __name__ == "__main__":
    main()
