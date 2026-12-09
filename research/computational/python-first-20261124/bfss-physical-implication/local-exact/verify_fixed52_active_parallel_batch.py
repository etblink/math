#!/usr/bin/env python3
"""Independent structural manifest and exact axiom-report audit for generated batches."""
import argparse
import hashlib
import json
import re
from pathlib import Path

BASE = "OAI/MathematicalPhysics/BFSS/Contrib/Kotler/Fixed52Generated"
NS = "FCP.BFSSFixed52.Generated"
AUDIT = "FCP.BFSSFixed52Independent.Generated"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SOURCES = {10:45,11:28,34:44,35:29,40:86,41:130,42:130,43:86,46:130,47:86,58:128,59:85,106:128,107:88,170:126,171:87}
PAIRS = [(0,42,"imag",5172,520),(0,43,"imag",4028,433),(2,42,"real",5172,530),(2,43,"real",4028,414)]


def expected_modules():
    result = []
    for b,n in sorted(SOURCES.items()):
        chunks = (n+9)//10
        names = [f"s{b}_{k}eq" for k in range(chunks)]
        names += [f"s{b}_{k}tail_eq" for k in reversed(range(chunks))]
        names += [f"source{b}_raw",f"source{b}_eq"]
        result.append((f"{BASE}/Source{b:03d}.lean", [NS+"."+r for r in names]))
    for i,b,_,_,_ in PAIRS:
        t = f"P{i}B{b:03d}"
        for k in range(6):
            result.append((f"{BASE}/{t}Rows{k}.lean",
                           [f"{NS}.{t}.row{j:02d}_eq" for j in range(8*k,8*k+8)]))
        result.append((f"{BASE}/{t}All.lean",
                       [f"{NS}.{t}.{r}" for r in ("rowTable_source","bucket_source")]))
        result.append((f"diagnostics/Fixed52Generated/{t}Audit.lean",
                       [f"{AUDIT}.{t}.{r}" for r in ("literal_zero","source_zero","active_zero")]))
    return result


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--generated",type=Path,required=True)
    p.add_argument("--evidence",type=Path,required=True)
    p.add_argument("--check-logs",action="store_true")
    a=p.parse_args()
    manifest=json.loads((a.generated/"manifest.json").read_text())
    assert manifest["seed"]=="ea83d318f36e1a2f169169dffc7b5a6efcebda46"
    assert manifest["gamma"]=="b9b8192055c70f0d001d7982669b9823c55562ed"
    assert manifest["source_blocks"]==sorted(SOURCES)
    assert [(c["plane"],c["bucket"],c["phase"],c["contributions"],c["keys"])
            for c in manifest["coverage"]]==PAIRS
    exp=expected_modules()
    assert len(exp)==48 and sum(len(r) for _,r in exp)==540
    assert [(m["path"],m["roots"]) for m in manifest["modules"]]==exp
    assert {str(x.relative_to(a.generated)) for x in a.generated.rglob("*.lean")}=={s for s,_ in exp}
    for m,(path,roots) in zip(manifest["modules"],exp):
        raw=(a.generated/path).read_bytes()
        assert hashlib.sha256(raw).hexdigest()==m["sha256"]
        s=raw.decode()
        assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
        assert re.findall(r"(?m)^#print axioms (\S+)$",s)==[r.split(".")[-1] for r in roots]
        if a.check_logs:
            log=(a.evidence/("generated-"+Path(path).stem+".log")).read_text()
            for bad in ("error:","error(lean.","sorryAx","unsolved goals","unknown identifier"):
                assert bad not in log,(path,bad)
            reports=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
            assert [n for n,_ in reports]==roots,(path,reports)
            for name,axioms in reports:
                assert {x.strip() for x in axioms.split(",") if x.strip()}<=ALLOWED,(name,axioms)
    (a.evidence/"generated-module-order.txt").write_text("".join(s+"\n" for s,_ in exp))
    if a.check_logs:
        statuses=(a.evidence/"generated-status.txt").read_text().splitlines()
        assert len(statuses)==2*len(exp)+1
        for k,(s,_) in enumerate(exp):
            stem=Path(s).stem
            assert statuses[2*k].startswith(f"module={stem} start=")
            assert statuses[2*k+1].startswith(f"module={stem} exit=0 end=")
        assert statuses[-1]=="BFSS_FIXED52_AB_GENERATED_MODULES_READY"
        print("BFSS_FIXED52_AB_BATCH_EXACT_ROOTS_AND_COVERAGE_PASS")
    else:
        print("BFSS_FIXED52_AB_GENERATED_MANIFEST_PASS")


if __name__=="__main__":
    main()
