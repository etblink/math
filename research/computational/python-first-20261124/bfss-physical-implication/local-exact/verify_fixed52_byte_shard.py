#!/usr/bin/env python3
"""Independent manifest, coverage, hash and axiom audit for each four-bucket shard."""
import argparse
import hashlib
import json
import re
from pathlib import Path

BASE="OAI/MathematicalPhysics/BFSS/Contrib/Kotler"
FOLDER="Fixed52Generated"
NS="FCP.BFSSFixed52.Generated"
AUDIT="FCP.BFSSFixed52Independent.Generated"
ALLOWED={"propext","Classical.choice","Quot.sound"}
SEED="ea83d318f36e1a2f169169dffc7b5a6efcebda46"
GAMMA="b9b8192055c70f0d001d7982669b9823c55562ed"
MASKS=(0,1,2,4,8,16,32,64,128)


def expected(repo,shard):
    assert 0<=shard<64
    raw=(repo/"lean"/BASE/"BFSSFixed52SeedData.lean").read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==SEED
    blocks=re.findall(r'"([0-9a-f]*)"',raw.decode())
    assert len(blocks)==256 and all(len(s)%6==0 for s in blocks)
    counts=[len(s)//6 for s in blocks]
    assert sum(counts)==19136 and max(counts)==130
    lo,hi=4*shard,4*(shard+1)
    sources=sorted({b^m for b in range(lo,hi) for m in MASKS})
    assert len(sources)==28
    exp=[]
    for b in sources:
        n=(counts[b]+9)//10
        names=[f"s{b}_{k}eq" for k in range(n)]
        names += [f"s{b}_{k}tail_eq" for k in reversed(range(n))]
        names += [f"source{b}_raw",f"source{b}_eq"]
        exp.append((f"{BASE}/{FOLDER}/Source{b:03d}.lean",[NS+"."+r for r in names]))
    coverage=[]
    for i in range(8):
        for b in range(lo,hi):
            t=f"P{i}B{b:03d}"
            names=[f"row{k:02d}_eq" for k in range(48)]+["rowTable_source","bucket_source"]
            exp.append((f"{BASE}/{FOLDER}/{t}All.lean",[f"{NS}.{t}.{r}" for r in names]))
            exp.append((f"diagnostics/{FOLDER}/{t}Audit.lean",[f"{AUDIT}.{t}.{r}" for r in ("byte_zero","source_zero","active_zero")]))
            n=16*counts[b]+4*sum(counts[b^m] for m in MASKS[1:])
            coverage.append((i,b,"imag" if i in {0,1,5,6} else "real",n))
    for i in range(8):
        t=f"P{i}R{lo:03d}"
        exp.append((f"diagnostics/{FOLDER}/{t}Range.lean",[f"{AUDIT}.{t}.range_zero"]))
    assert len(exp)==100 and len({p for p,_ in exp})==100
    # Exact integer partition of all 2048 pair indices; formal range proofs
    # are required separately and cannot be replaced by this set check.
    partition=[(i,b) for s in range(64) for i in range(8) for b in range(4*s,4*s+4)]
    assert len(partition)==len(set(partition))==2048
    assert set(partition)=={(i,b) for i in range(8) for b in range(256)}
    return sources,coverage,exp


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",type=Path,default=Path("."))
    p.add_argument("--generated",type=Path,required=True)
    p.add_argument("--evidence",type=Path,required=True)
    p.add_argument("--shard",type=int,required=True)
    p.add_argument("--check-logs",action="store_true")
    a=p.parse_args()
    sources,coverage,exp=expected(a.repo,a.shard)
    m=json.loads((a.generated/"manifest.json").read_text())
    assert (m["seed"],m["gamma"],m["shard"],m["lo"],m["hi"])==(SEED,GAMMA,a.shard,4*a.shard,4*a.shard+4)
    assert m["source_blocks"]==sources
    assert [(c["plane"],c["bucket"],c["phase"],c["contributions"]) for c in m["coverage"]]==coverage
    assert all(0<c["keys"]<=c["contributions"] for c in m["coverage"])
    assert [(x["path"],x["roots"]) for x in m["modules"]]==exp
    assert {str(x.relative_to(a.generated)) for x in a.generated.rglob("*.lean")}=={s for s,_ in exp}
    for module,(path,roots) in zip(m["modules"],exp):
        raw=(a.generated/path).read_bytes()
        assert hashlib.sha256(raw).hexdigest()==module["sha256"]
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
        assert statuses[-1]=="BFSS_FIXED52_AE_GENERATED_MODULES_READY"
        print("BFSS_FIXED52_AE_SHARD_EXACT_ROOTS_AND_COVERAGE_PASS")
    else:
        print("BFSS_FIXED52_AE_GENERATED_MANIFEST_PASS")


if __name__=="__main__":
    main()
