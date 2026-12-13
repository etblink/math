"""Strict AU generated donor and pilot compile/replay, from the repository root."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from qualify_fixed52_color_template_library import (
    inventory, run, check_roots, compiled_path, digest,
)

PREFIX = "diagnostics.Fixed52ColorSourcePilot."
NS = "FCP.BFSSFixed52ColorSourcePilot."
PILOT_DIR = Path("lean/diagnostics/Fixed52ColorSourcePilot")
EXPECTED_BATCHES = [2,3,4,5,6,7,8,9,14,16,20,24,25,26,28,34,35,39]


def modules(e):
    ao = inventory(e)
    d = json.loads((e/"pilot-generated"/"manifest.json").read_text())
    assert (d["seedBlob"],d["block"],d["sourceRecords"],d["sectors"],d["coordinates"],
            d["emittedRecords"],d["templates"]) == (
                "ea83d318f36e1a2f169169dffc7b5a6efcebda46",41,130,38,1616,764,33)
    required = ["diagnostics.Fixed52ColorTemplates.Batch%03d"%i for i in EXPECTED_BATCHES]
    assert d["batches"] == required
    chosen = [m for m in ao if m["module"] in required or
              m["module"] == "diagnostics.Fixed52ColorTemplates.Basis"]
    assert len(chosen) == 19 and sum(len(m["roots"]) for m in chosen) == 119
    chunks = d["chunks"]
    assert len(chunks) == 8
    assert sum(c["sectors"] for c in chunks) == 38
    assert sum(c["coordinates"] for c in chunks) == 1616
    assert sum(c["records"] for c in chunks) == 130
    assert all(0 < c["sectors"] <= 8 and 0 < c["coordinates"] <= 256 for c in chunks)
    names = [f"Chunk{i:03d}" for i in range(8)] + ["Assembly"]
    expected_roots = [[NS+f"chunk_{i:03d}_block"] for i in range(8)] + [[NS+r for r in (
        "pilot_block41_sorted_eq","pilot_block41_perm","pilot_block41_coefficient","pilot_global_residual")]]
    assert [m["module"] for m in d["modules"]] == [PREFIX+n for n in names]
    assert [m["file"] for m in d["modules"]] == [n+".lean" for n in names]
    assert [m["roots"] for m in d["modules"]] == expected_roots
    assert {p.name for p in PILOT_DIR.iterdir()} == {n+".lean" for n in names}
    for m in d["modules"]:
        p = PILOT_DIR/m["file"]
        assert p.read_bytes() == (e/"pilot-generated"/m["file"]).read_bytes()
        s = p.read_text()
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s),p
        assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
        assert [NS+r for r in re.findall(r"(?m)^#print axioms (\S+)$",s)] == m["roots"],p
    selected = chosen+d["modules"]
    assert len(selected) == 28 and sum(len(m["roots"]) for m in selected) == 131
    return selected


def main():
    phase,e = sys.argv[1],Path(sys.argv[2]).resolve()
    selected = modules(e)
    status = e/"generated-compile-status.txt"
    manifest = e/"generated-compiled-manifest.json"
    replay = e/"generated-replay-status.txt"
    expected = [m["module"]+" exit=0" for m in selected]
    if phase == "compile":
        receipts = {}
        for item in selected:
            mod = item["module"]
            rel = mod.replace(".","/")+".lean"
            out = compiled_path(mod)
            assert not out.exists(),out
            out.parent.mkdir(parents=True,exist_ok=True)
            log = e/(mod+".compile.log")
            timing = e/(mod+".compile-time.txt")
            run(["/usr/bin/time","-f","wall_seconds=%e max_rss_kib=%M exit=%x",
                 "-o",str(timing),"timeout","--kill-after=10s","150s","stdbuf","-oL","-eL",
                 "lake","env","lean","-R",".","-DElab.async=false","-DautoImplicit=false",
                 "-DwarningAsError=true","-o",str(out.relative_to("lean")),rel],log)
            check_roots(log,item["roots"])
            assert out.stat().st_size>0
            assert re.fullmatch(r"wall_seconds=[0-9.]+ max_rss_kib=\d+ exit=0",timing.read_text().strip())
            receipts[mod] = {}
            for suffix in ("",".server",".private"):
                p = Path(str(out)+suffix)
                if p.exists():
                    receipts[mod][str(p)] = digest(p)
                    dest = e/"compiled"/p.relative_to("lean")
                    dest.parent.mkdir(parents=True,exist_ok=True)
                    shutil.copyfile(p,dest)
            with status.open("a") as f:
                f.write(mod+" exit=0\n")
            manifest.write_text(json.dumps(receipts,indent=2)+"\n")
            print("AU COMPILE PASS",mod,timing.read_text().strip(),flush=True)
        assert status.read_text().splitlines() == expected
    elif phase == "replay":
        receipts = json.loads(manifest.read_text())
        assert list(receipts) == [m["module"] for m in selected]
        assert status.read_text().splitlines() == expected
        for item in selected:
            mod = item["module"]
            check_roots(e/(mod+".compile.log"),item["roots"])
            assert str(compiled_path(mod)) in receipts[mod]
            for file,h in receipts[mod].items():
                assert digest(Path(file)) == digest(e/"compiled"/Path(file).relative_to("lean")) == h
            run(["timeout","--kill-after=10s","150s","lake","env","leanchecker","-v",mod],
                e/(mod+".replay.log"))
            for file,h in receipts[mod].items():
                assert digest(Path(file)) == h
            with replay.open("a") as f:
                f.write(mod+" exit=0\n")
        assert replay.read_text().splitlines() == expected
        assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip() == os.environ["GITHUB_SHA"]
        subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
        modules(e)
        print("BFSS_FIXED52_AU_GENERATED_SOURCE_BLOCK_STRICT_GREEN",flush=True)
    else:
        raise ValueError(phase)


if __name__ == "__main__":
    main()
