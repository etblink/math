"""Strict compile/replay of selected AO donors and the AV largest-class pilot."""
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

PREFIX = "diagnostics.Fixed52ColorPartitionPilot."
NS = "FCP.BFSSFixed52ColorPartitionPilot."
PILOT_DIR = Path("lean/diagnostics/Fixed52ColorPartitionPilot")
BLOCKS = [36,37,40,41,68,69,72,73]
BATCHES = [1,2,3,4,5,6,7,8,9,14,16,20,24,25,26,28,31,34,35,39]


def modules(e):
    ao = inventory(e)
    d = json.loads((e/"pilot-generated"/"manifest.json").read_text())
    assert (d["seedBlob"],d["group"],d["blocks"],d["sectors"],d["coordinates"],
            d["emittedRecords"],d["templates"]) == (
                "ea83d318f36e1a2f169169dffc7b5a6efcebda46",36,BLOCKS,50,1808,858,38)
    required = ["diagnostics.Fixed52ColorTemplates.Batch%03d"%i for i in BATCHES]
    assert d["batches"] == required
    chosen = [m for m in ao if m["module"] in required or
              m["module"] == "diagnostics.Fixed52ColorTemplates.Basis"]
    assert len(chosen) == 21 and sum(len(m["roots"]) for m in chosen) == 127
    chunks = d["chunks"]
    assert len(chunks) == 8
    assert sum(c["sectors"] for c in chunks) == 50
    assert sum(c["coordinates"] for c in chunks) == 1808
    assert sum(c["records"] for c in chunks) == 858
    assert all(0 < c["sectors"] <= 16 and 0 < c["coordinates"] <= 256 for c in chunks)
    part = d["partition"]
    assert len(part)==72 and sorted(b for g in part for b in g["blocks"])==list(range(256))
    assert sum(g["sectors"] for g in part)==2392
    assert sum(g["coordinates"] for g in part)==39856
    assert sum(g["records"] for g in part)==19136
    assert [sum(len(g["blocks"])==k for g in part) for k in (2,4,8)]==[32,32,8]
    names = [f"Chunk{i:03d}" for i in range(8)] + ["GroupData"] + [f"Block{b:03d}" for b in BLOCKS]+["Assembly"]
    roots = [[NS+f"chunk_{i:03d}_{s}" for s in ("emitted","bound","zero")] for i in range(8)]
    roots += [[NS+"group_records_bound",NS+"group_records_zero"]]
    roots += [[NS+f"block{b:03d}_checked",NS+f"block{b:03d}_perm"] for b in BLOCKS]
    roots += [[NS+s for s in ("pilot_group_source","pilot_group_zero","pilot_outside_control")]]
    assert [m["module"] for m in d["modules"]] == [PREFIX+n for n in names]
    assert [m["file"] for m in d["modules"]] == [n+".lean" for n in names]
    assert [m["roots"] for m in d["modules"]] == roots
    assert {p.name for p in PILOT_DIR.iterdir()} == {n+".lean" for n in names}
    for m in d["modules"]:
        p = PILOT_DIR/m["file"]
        assert p.read_bytes() == (e/"pilot-generated"/m["file"]).read_bytes()
        s = p.read_text()
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s),p
        assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
        assert [NS+r for r in re.findall(r"(?m)^#print axioms (\S+)$",s)] == m["roots"],p
    selected = chosen+d["modules"]
    assert len(selected) == 39 and sum(len(m["roots"]) for m in selected) == 172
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
            print("AV COMPILE PASS",mod,timing.read_text().strip(),flush=True)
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
        print("BFSS_FIXED52_AV_GENERATED_PARTITION_PILOT_STRICT_GREEN",flush=True)
    else:
        raise ValueError(phase)


if __name__ == "__main__":
    main()
