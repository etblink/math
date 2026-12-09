#!/usr/bin/env python3
"""Generate one of 64 disjoint active-bucket shards; all certificates are Lean checked."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import generate_fixed52_active_buckets as base

BASE, MOD, FOLDER, NS = base.BASE, base.MOD, base.FOLDER, base.NS
AUDIT = "FCP.BFSSFixed52Independent.Generated"


def compact_module(i, b, rows):
    t = base.tag(i,b)
    ns = NS+"."+t
    phase = "phaseImag" if i in base.IMAG else "phaseReal"
    sources = sorted({spec[-1] for spec,_ in rows})
    s = base.header([MOD+".BFSSFixed52ByteParity"]+
                    [f"{MOD}.{FOLDER}.Source{c:03d}" for c in sources],ns)
    for (j,e,k,f,w,c),_ in rows:
        n = base.row_name(j,e)
        s += f"""def {n} : List (ℕ × ℤ) :=
  byteRow {NS}.source{c} ({j},{e}) ({k},{f}) ({w})

theorem {n}_eq :
    rowPhaseRecords (globalBlockRecords (sourceBucket {i} ({j},{e}) {b})) {i} ({j},{e})
      ({phase} (residualPhase {i} ({j},{e}))) = {n} := by
  have hs : sourceBucket {i} ({j},{e}) {b} = {c} := by decide +kernel
  have hq : arithmeticPartner {i} ({j},{e}) = ({k},{f}) := by decide +kernel
  have hw : arithmeticRowSign {i} ({j},{e}) * {phase} (residualPhase {i} ({j},{e})) = {w} := by decide +kernel
  unfold {n}
  rw [rowPhaseRecords_eq_byteRow, hs, {NS}.source{c}_eq, hq, hw]

#print axioms {n}_eq

"""
    agg=base.aggregate_module(i,b)
    # Use exactly the qualified finite-table pattern, but the rows are in this module.
    s+=agg[agg.index("def rowTable :"):].replace("literalRows","byteRows")
    return s


def audit_module(i,b):
    return base.audit_module(i,b).replace("literalRows","byteRows").replace("literal_zero","byte_zero")


def range_module(i,lo,hi):
    t=f"P{i}R{lo:03d}"
    ns=AUDIT+"."+t
    s=base.header([MOD+".BFSSFixed52ActiveRange"]+
                  [f"diagnostics.{FOLDER}.{base.tag(i,b)}Audit" for b in range(lo,hi)],ns)
    s+=f"theorem range_zero : ActiveBucketRange {i} {lo} {hi} := by\n"
    for b in range(lo,hi):
        s+=f"""  have h{b} : ActiveBucketRange {i} {b} {b+1} :=
    activeBucketRange_single {i} ({b} : Fin 256) {AUDIT}.{base.tag(i,b)}.active_zero
"""
    s+=f"""  have hl : ActiveBucketRange {i} {lo} {lo+2} :=
    activeBucketRange_join {i} {lo} {lo+1} {lo+2} h{lo} h{lo+1}
  have hr : ActiveBucketRange {i} {lo+2} {hi} :=
    activeBucketRange_join {i} {lo+2} {lo+3} {hi} h{lo+2} h{lo+3}
  exact activeBucketRange_join {i} {lo} {lo+2} {hi} hl hr

#print axioms range_zero

end {ns}
"""
    return s


def generate(repo,out,shard,reverse):
    assert 0<=shard<64
    lo,hi=4*shard,4*(shard+1)
    pairs=[(i,b) for i in range(8) for b in range(lo,hi)]
    if reverse:
        pairs.reverse()
    strings,blocks,perm,sign=base.source_data(repo)
    data={}
    for i,b in pairs:
        data[i,b]=base.replay(i,b,blocks,perm,sign)
    pairs.sort()
    used=sorted({spec[-1] for rows,_ in data.values() for spec,_ in rows})
    out.mkdir(parents=True,exist_ok=False)
    modules=[]
    def emit(path,ns,s):
        dst=out/path
        dst.parent.mkdir(parents=True,exist_ok=True)
        raw=s.encode()
        dst.write_bytes(raw)
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
        modules.append({"path":path,"sha256":hashlib.sha256(raw).hexdigest(),
                        "roots":[ns+"."+n for n in re.findall(r"(?m)^#print axioms (\S+)$",s)]})
    for b in used:
        emit(f"{BASE}/{FOLDER}/Source{b:03d}.lean",NS,base.source_module(b,strings,blocks))
    coverage=[]
    for i,b in pairs:
        rows,keys=data[i,b]
        t=base.tag(i,b)
        coverage.append({"plane":i,"bucket":b,"phase":"imag" if i in base.IMAG else "real",
                         "contributions":sum(len(rs) for _,rs in rows),"keys":keys})
        emit(f"{BASE}/{FOLDER}/{t}All.lean",NS+"."+t,compact_module(i,b,rows))
        emit(f"diagnostics/{FOLDER}/{t}Audit.lean",AUDIT+"."+t,audit_module(i,b))
    for i in range(8):
        t=f"P{i}R{lo:03d}"
        emit(f"diagnostics/{FOLDER}/{t}Range.lean",AUDIT+"."+t,range_module(i,lo,hi))
    manifest={"seed":base.SEED_PIN,"gamma":base.GAMMA_PIN,"shard":shard,"lo":lo,"hi":hi,
              "source_blocks":used,"coverage":coverage,"modules":modules}
    (out/"manifest.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(f"Shard {shard}: {len(modules)} modules, {sum(len(m['roots']) for m in modules)} roots, {len(pairs)} active buckets")


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",type=Path,default=Path("."))
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--shard",type=int,required=True)
    p.add_argument("--reverse",action="store_true")
    a=p.parse_args()
    generate(a.repo,a.output,a.shard,a.reverse)


if __name__=="__main__":
    main()
