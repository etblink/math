"""Strict compile/replay driver for the generated AO catalog (run from repo root)."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

NATIVE = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorResidual"
NS = "FCP.BFSSFixed52."
NATIVE_ROOTS = [NS + n for n in (
    "packedAction_eq_arithmeticMajorana", "packedColorPlane_integer_at",
    "colorPairByte_eq", "colorByteResidual_eq", "templateResidual_scale")]
PREFIX = "diagnostics.Fixed52ColorTemplates."
SOURCE_DIR = Path("lean/diagnostics/Fixed52ColorTemplates")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def inventory(e):
    d = json.loads((e / "generated" / "manifest.json").read_text())
    assert d["seedBlob"] == "ea83d318f36e1a2f169169dffc7b5a6efcebda46"
    assert (d["templates"], d["coordinates"], d["batches"]) == (171, 8361, 40)
    assert d["widthCounts"] == {"0":1,"2":2,"4":66,"6":98,"8":4}
    entries = d["entries"]
    assert [t["id"] for t in entries] == list(range(171))
    assert all(len(t["v"]) == 2 ** t["k"] for t in entries)
    assert sum(len(t["v"]) for t in entries) == 8361
    assert len({(t["k"],tuple(t["v"])) for t in entries}) == 171
    for t in entries:
        for m in range(len(t["v"])):
            assert sum((-1 if m >> j & 1 else 1)*t["v"][m ^ (1 << j)]
                       for j in range(t["k"])) == 0
    names = ["Basis"] + [f"Batch{i:03d}" for i in range(40)] + ["Catalog"]
    assert [m["module"] for m in d["modules"]] == [PREFIX+n for n in names]
    assert [m["file"] for m in d["modules"]] == [n+".lean" for n in names]
    assert {p.name for p in SOURCE_DIR.iterdir()} == {n+".lean" for n in names}
    roots = [r for m in d["modules"] for r in m["roots"]]
    ns = "FCP.BFSSFixed52ColorTemplates."
    expected = {ns+"template_zero_of_chunks",ns+"template_negative_control",
                ns+"catalog_count",ns+"catalog_all_zero"}
    expected |= {ns+f"template_{i:03d}_zero" for i in range(171)}
    expected |= {ns+f"batch_{i:03d}_zero" for i in range(40)}
    assert len(roots) == len(expected) == 215 and set(roots) == expected
    for m in d["modules"]:
        p = SOURCE_DIR/m["file"]
        assert p.read_bytes() == (e/"generated"/m["file"]).read_bytes()
        s = p.read_text()
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s),p
        assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
        assert [ns+r for r in re.findall(r"(?m)^#print axioms (\S+)$",s)] == m["roots"],p
    return [{"module":NATIVE,"roots":NATIVE_ROOTS},*d["modules"]]


def run(cmd,log):
    with log.open("w") as f:
        proc = subprocess.Popen(cmd,cwd="lean",stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT,text=True,bufsize=1)
        for line in proc.stdout:
            f.write(line)
            print(line,end="",flush=True)
        rc = proc.wait()
    assert rc == 0,(log,rc)


def check_roots(log, names):
    s=log.read_text()
    assert not any(b in s for b in ("error:","error(lean.","sorryAx","unsolved goals","unknown identifier")),log
    reports=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert [n for n,_ in reports] == names,(log,reports,names)
    for n,ax in reports:
        assert {a.strip() for a in ax.split(",") if a.strip()} <= ALLOWED,(n,ax)


def compiled_path(module):
    return Path("lean/.lake/build/lib/lean") / (module.replace(".","/")+".olean")


def main():
    phase,e = sys.argv[1],Path(sys.argv[2]).resolve()
    modules=inventory(e)
    assert len(modules)==43
    assert sum(len(m["roots"]) for m in modules)==220
    if phase == "compile":
        receipts={}
        for item in modules:
            module=item["module"]
            rel=module.replace(".","/")+".lean"
            out=compiled_path(module)
            assert not out.exists(),out
            out.parent.mkdir(parents=True,exist_ok=True)
            log=e/(module+".compile.log")
            timing=e/(module+".compile-time.txt")
            run(["/usr/bin/time","-f","wall_seconds=%e max_rss_kib=%M exit=%x",
                 "-o",str(timing),"timeout","--kill-after=10s","150s","stdbuf","-oL","-eL",
                 "lake","env","lean","-R",".","-DElab.async=false","-DautoImplicit=false",
                 "-DwarningAsError=true","-o",str(out.relative_to("lean")),rel],log)
            check_roots(log,item["roots"])
            assert out.stat().st_size>0
            assert re.fullmatch(r"wall_seconds=[0-9.]+ max_rss_kib=\d+ exit=0",timing.read_text().strip())
            receipts[module]={}
            for suffix in ("",".server",".private"):
                p=Path(str(out)+suffix)
                if p.exists():
                    receipts[module][str(p)]=digest(p)
                    dest=e/"compiled"/p.relative_to("lean")
                    dest.parent.mkdir(parents=True,exist_ok=True)
                    shutil.copyfile(p,dest)
            with (e/"compile-status.txt").open("a") as f:
                f.write(module+" exit=0\n")
            (e/"compiled-manifest.json").write_text(json.dumps(receipts,indent=2)+"\n")
            print("AO COMPILE PASS",module,timing.read_text().strip(),flush=True)
        print("BFSS_FIXED52_AO_COMPLETE_CATALOG_COMPILE_PASS",flush=True)
    elif phase == "replay":
        receipts=json.loads((e/"compiled-manifest.json").read_text())
        assert list(receipts)==[m["module"] for m in modules]
        assert (e/"compile-status.txt").read_text().splitlines()==[m["module"]+" exit=0" for m in modules]
        for item in modules:
            module=item["module"]
            check_roots(e/(module+".compile.log"),item["roots"])
            assert str(compiled_path(module)) in receipts[module]
            for file,h in receipts[module].items():
                assert digest(Path(file))==digest(e/"compiled"/Path(file).relative_to("lean"))==h
            log=e/(module+".replay.log")
            run(["timeout","--kill-after=10s","150s","lake","env","leanchecker","-v",module],log)
            for file,h in receipts[module].items():
                assert digest(Path(file))==h
            with (e/"replay-status.txt").open("a") as f:
                f.write(module+" exit=0\n")
        assert (e/"replay-status.txt").read_text().splitlines()==[m["module"]+" exit=0" for m in modules]
        assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==os.environ["GITHUB_SHA"]
        subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
        inventory(e)
        print("BFSS_FIXED52_AO_COMPLETE_SHARED_TEMPLATE_LIBRARY_STRICT_GREEN",flush=True)
    else:
        raise ValueError(phase)


if __name__ == "__main__":
    main()
