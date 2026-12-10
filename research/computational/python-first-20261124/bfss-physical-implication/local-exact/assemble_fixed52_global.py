#!/usr/bin/env python3
"""Reconcile qualified AF/AG/AH/AI evidence, then generate the unconditional consumer."""
import argparse
import json
from pathlib import Path
import re
import shutil

import transfer_fixed52_byte_shards_r2 as transfer
import generate_fixed52_block_checks as blockgen

AF="90c67b804b474113efd92390be09d40249dff7ef"
AG="8cdf9bbae927ef4ab047ed8619c004bb835dba92"
AH="a04b36faf9c696f43cb620297b36e53cc9dc68aa"
AI="3331929cfc71c2ba42bd95af544e3828ab009c41"
NS="FCP.BFSSFixed52Independent"
ALLOWED={"propext","Classical.choice","Quot.sound"}


def txt(p):
    return p.read_text().strip()


def obj(p):
    return json.loads(p.read_text())


def digest(p):
    return transfer.digest(p)


def receipts(p):
    out={}
    for line in p.read_text().splitlines():
        h,n=line.split("  ",1)
        assert re.fullmatch(r"[0-9a-f]{64}",h) and n not in out,(p,n)
        out[n]=h
    return out


def check_roots(p,roots):
    log=p.read_text()
    for bad in ("error:","error(lean.","sorryAx","unsolved goals","unknown identifier"):
        assert bad not in log,(p,bad)
    reports=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    assert [n for n,_ in reports]==roots,(p,reports)
    for n,a in reports:
        assert {x.strip() for x in a.split(",") if x.strip()}<=ALLOWED,(p,n,a)


def environment(p,e):
    for n in ("environment-sha256.txt","lean-version.txt","mathlib-pins.log"):
        assert (p/n).read_bytes()==(e/n).read_bytes(),(p,n)


def stage(lean,received,e):
    """Validate all inputs before installing any compiled proof objects."""
    af=received/"af"
    ag=received/"ag"
    ah=received/"ah"
    ai=received/"ai"
    afstem=f"bfss-fixed52-af-cross-shard-replay-{AF}-1-"
    agstem=f"bfss-fixed52-ag-remaining-shards-{AG}-1-shard-"
    ahstem=f"bfss-fixed52-ah-paired-replay-{AH}-1-pair-"
    assert {p.name for p in af.iterdir()}=={afstem+"shard-0",afstem+"shard-1",afstem+"receiver"}
    assert {p.name for p in ag.iterdir()}=={agstem+str(s) for s in range(2,64)}
    assert {p.name for p in ah.iterdir()}=={ahstem+str(s) for s in range(2,64,2)}
    pool=e/"producer-links"
    pool.mkdir()
    for s in range(64):
        source=(af/(afstem+f"shard-{s}")) if s<2 else (ag/(agstem+str(s)))
        (pool/str(s)).symlink_to(source.resolve(),target_is_directory=True)
    merged={}
    selected={}
    pair_rows=[]
    for first in range(0,64,2):
        second=first+1
        peer=af/(afstem+"receiver") if first==0 else ah/(ahstem+str(first))
        assert txt(peer/"tested-sha.txt")==(AF if first==0 else AH)
        sentinel="BFSS_FIXED52_AF_CROSS_SHARD_KERNEL_REPLAY_STRICT_GREEN" if first==0 else "BFSS_FIXED52_AH_PAIRED_KERNEL_REPLAY_STRICT_GREEN"
        assert txt(peer/"qualification.log")==sentinel
        environment(peer,e)
        assert (peer/"native-olean-sha256.txt").read_bytes()==(e/"native-olean-sha256.txt").read_bytes()
        if first:
            assert txt(peer/"pair-id.txt")==f"{first} {second}"
            assert txt(peer/"pair-audit-status.txt")=="pair_audit_exit=0"
            assert txt(peer/"source-resolution-regression.log").splitlines()[-1]=="BFSS_FIXED52_AH_SOURCE_RESOLUTION_REGRESSION_PASS"
            check_roots(peer/"pair-audit.log",[f"{NS}.pair_plane{i}_range{4*first}_{4*first+8}" for i in range(8)])
        else:
            assert txt(peer/"cross-shard-audit-status.txt")=="cross_shard_audit_exit=0"
            check_roots(peer/"cross-shard-audit.log",[f"{NS}.cross_shard_plane{i}_range0_8" for i in range(8)]+[f"{NS}.activeBucketRange_shards_all",f"{NS}.original_fixed52_shard_annihilation"])
        work=e/f"pair-{first:02d}"
        work.mkdir()
        for n in ("environment-sha256.txt","lean-version.txt"):
            shutil.copyfile(e/n,work/n)
        transfer.SHARDS=(first,second)
        transfer.PREFIX="BFSS_FIXED52_AF" if first==0 else "BFSS_FIXED52_AG"
        paths,chosen=transfer.validate(lean,pool,work,AF if first==0 else AG)
        assert len(paths)==192
        m=obj(work/"merged-manifest.json")
        assert m==obj(peer/"merged-manifest.json")
        statuses=(peer/"replay-status.txt").read_text().splitlines()
        assert len(statuses)==len(paths)
        prior=receipts(peer/"replayed-olean-sha256.txt")
        exact={}
        for x,p,line in zip(m,paths,statuses):
            assert x["path"]==p
            module=p[:-5].replace("/",".")
            assert line.startswith(f"module={module} exit=0 start="),(first,line)
            src,bypath=chosen[p]
            names=transfer.compiled_names(p)
            hashes={n:bypath[n] for n in names if n in bypath}
            assert names[0] in hashes
            exact.update(hashes)
            if p in merged:
                assert transfer.phase(p)==0 and merged[p]==x
                # Only merge byte-identical compiled shared modules, including sidecars.
                old=selected[p][1]
                assert old==hashes,("shared compiled source disagreement",p,first,old,hashes)
            else:
                merged[p]=x
                selected[p]=(src/"compiled",hashes)
        assert exact==prior,(first,"replayed object closure differs")
        pair_rows.append({"first":first,"second":second,"replay_count":len(paths),"qualified_sha":AF if first==0 else AH})
        print(f"pair={first},{second} exact replay receipts PASS",flush=True)
    paths=sorted(merged,key=lambda p:(transfer.phase(p),p))
    assert [sum(transfer.phase(p)==i for p in paths) for i in range(4)]==[256,2048,2048,512]
    assert len(paths)==4864 and len({Path(p).stem for p in paths})==4864
    assert sum(x["replay_count"] for x in pair_rows)==6144

    assert txt(ai/"tested-sha.txt")==AI
    assert txt(ai/"qualification.log")=="BFSS_FIXED52_AI_UNIVERSAL_BLOCK_CHECK_STRICT_GREEN"
    environment(ai,e)
    assert txt(ai/"compile-status.txt")=="33/33"
    assert txt(ai/"kernel-replay-status.txt")=="replay_exit=0"
    assert txt(ai/"consumer-status.txt")=="consumer_exit=0"
    regen=e/"ai-regenerated"
    blockgen.generate(lean.parent,regen)
    assert {p.relative_to(regen) for p in regen.rglob("*") if p.is_file()}=={p.relative_to(ai/"generated") for p in (ai/"generated").rglob("*") if p.is_file()}
    for p in regen.rglob("*"):
        if p.is_file():
            assert p.read_bytes()==(ai/"generated"/p.relative_to(regen)).read_bytes()
    bm=obj(regen/"manifest.json")
    assert len(bm)==33 and sum(len(x["roots"]) for x in bm)==290
    rows=obj(ai/"compiled-manifest.json")
    bypath={x["path"]:x["sha256"] for x in rows}
    assert len(bypath)==len(rows)
    allowed={n for x in bm for n in transfer.compiled_names(x["path"])}
    assert {transfer.compiled_names(x["path"])[0] for x in bm}<=set(bypath)<=allowed
    assert {str(p.relative_to(ai/"compiled")) for p in (ai/"compiled").rglob("*") if p.is_file()}==set(bypath)
    for x in bm:
        check_roots(ai/f"compile-{Path(x['path']).stem}.log",x["roots"])
    check_roots(ai/"consumer.log",[f"{NS}.original_fixed52_all_blocks_checked"])
    for n,h in bypath.items():
        assert re.fullmatch(r"[0-9a-f]{64}",h) and digest(ai/"compiled"/n)==h
    for x in bm:
        p=x["path"]
        assert p not in selected
        selected[p]=(ai/"compiled",{n:bypath[n] for n in transfer.compiled_names(p) if n in bypath})
    assert len(selected)==4897
    installed={}
    for p,(src,hashes) in selected.items():
        for n,h in hashes.items():
            dst=lean/n
            assert n not in installed and not dst.exists(),n
            dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src/n,dst)
            assert digest(dst)==h
            installed[n]=h
    (e/"installed-sha256.txt").write_text("".join(f"{h}  {n}\n" for n,h in sorted(installed.items())))
    (e/"global-manifest.json").write_text(json.dumps([merged[p] for p in paths]+bm,indent=2,sort_keys=True)+"\n")
    (e/"pair-reconciliation.json").write_text(json.dumps(pair_rows,indent=2)+"\n")
    print("BFSS_FIXED52_AJ_EXACT_GLOBAL_CLOSURE_READY",flush=True)


def emit(lean,e):
    out=e/"assembly"
    out.mkdir()
    def put(name,imports,body):
        lines=[*(f"import {m}" for m in imports),"","set_option autoImplicit false","set_option warningAsError true","set_option maxRecDepth 4096","",f"namespace {NS}","noncomputable section",
               "open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52",
               "open FCP.BFSSP3AuxHardyG18G","",*body,"","end",f"end {NS}",""]
        p=Path("diagnostics")/f"{name}.lean"
        raw="\n".join(lines)
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",raw)
        assert not (lean/p).exists()
        (lean/p).write_text(raw)
        (out/p.name).write_text(raw)
    for i in range(8):
        imports=["OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange"]+[f"diagnostics.Fixed52Generated.P{i}R{k:03d}Range" for k in range(0,256,4)]
        lines=[]
        # Rebuild paired theorems using the exact same adjacent join as AF/AH.
        for lo in range(0,256,8):
            lines += [f"theorem global_plane{i}_range{lo}_{lo+8} : ActiveBucketRange {i} {lo} {lo+8} :=",
                      f"  activeBucketRange_join {i} {lo} {lo+4} {lo+8}",
                      f"    {NS}.Generated.P{i}R{lo:03d}.range_zero {NS}.Generated.P{i}R{lo+4:03d}.range_zero",""]
        for width in (16,32,64,128,256):
            for lo in range(0,256,width):
                mid=lo+width//2
                hi=lo+width
                lines += [f"theorem global_plane{i}_range{lo}_{hi} : ActiveBucketRange {i} {lo} {hi} :=",
                          f"  activeBucketRange_join {i} {lo} {mid} {hi}",
                          f"    global_plane{i}_range{lo}_{mid} global_plane{i}_range{mid}_{hi}",""]
        lines += [f"#print axioms global_plane{i}_range0_256"]
        put(f"BFSSFixed52GlobalPlane{i}",imports,lines)
    imports=[f"diagnostics.BFSSFixed52GlobalPlane{i}" for i in range(8)]+["diagnostics.Fixed52BlockChecks.All","diagnostics.BFSSFixed52Bucket0Imag0Audit"]
    lines=["attribute [local irreducible] pairedAlgebraData blockCheck bucketSortedZero",
           "theorem original_fixed52_global_active_range (i : SpaceIndex) (hi : i ≠ 8) :",
           "    ActiveBucketRange i 0 256 := by","  fin_cases i"]
    lines += [f"  · exact global_plane{i}_range0_256" for i in range(8)]
    lines += ["  · exact False.elim (hi rfl)","#print axioms original_fixed52_global_active_range","",
              "theorem original_fixed52_unconditional_annihilation (i : SpaceIndex) (hi : i ≠ 8) :",
              "    planeK pairedAlgebraData i originalFixed52Seed = 0 :=",
              "  original_fixed52_active_bucket_annihilation i hi BlockChecks.all_blocks_checked",
              "    (activeBucketRange_all i (original_fixed52_global_active_range i hi))",
              "#print axioms original_fixed52_unconditional_annihilation","",
              "theorem original_fixed52_nonzero_annihilation :",
              "    originalFixed52Seed ≠ 0 ∧",
              "      ∀ i : SpaceIndex, i ≠ 8 → planeK pairedAlgebraData i originalFixed52Seed = 0 :=",
              "  ⟨original_fixed52_seed_ne_zero, original_fixed52_unconditional_annihilation⟩",
              "#print axioms original_fixed52_nonzero_annihilation"]
    put("BFSSFixed52GlobalAudit",imports,lines)
    put("BFSSFixed52GlobalConsumer",["diagnostics.BFSSFixed52GlobalAudit"],[
        "attribute [local irreducible] pairedAlgebraData",
        "theorem original_fixed52_global_consumer :",
        "    ∃ psi : Fermion 2, psi ≠ 0 ∧",
        "      ∀ i : SpaceIndex, i ≠ 8 → planeK pairedAlgebraData i psi = 0 :=",
        "  ⟨originalFixed52Seed, original_fixed52_nonzero_annihilation⟩",
        "#print axioms original_fixed52_global_consumer"])


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--lean",type=Path,required=True)
    p.add_argument("--received",type=Path,required=True)
    p.add_argument("--evidence",type=Path,required=True)
    a=p.parse_args()
    lean,received,e=a.lean.resolve(),a.received.resolve(),a.evidence.resolve()
    stage(lean,received,e)
    emit(lean,e)


if __name__=="__main__":
    main()
