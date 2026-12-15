"""Assemble the exact qualified BA and AX archives; no local certificate rebuild."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import zipfile

import qualify_fixed52_exchange_shards as ba
import recover_fixed52_exchange_shards as recovery
from qualify_fixed52_exchange_shards import BASE_EXPECTED, ROOT, NS, digest, check_roots, run

R2="0b1416b4c5ae25da68a20d935c40d07586b7cecd"
R3="26d7bef48d17b2994848c28d360676773f4f1830"
AX="e9102abebd98c922d3729fd04ae69a406c941a10"
AX_RUN=49212071198
AX_ART=(16718513347,455263558,"b36c929971fb6ee7ee431a8518f470cd95be3f48589bc48532af3f32647eae73")
# shard, run, attempt, job ID, artifact ID, archive bytes, archive SHA256
BA=[
(0,49600048186,2,152840696223,16923852779,43934691,"00108cafb7d4ceba90ffd3c6247ad94f9299a91e60edfd670fd4ca1bf0fdd9bd"),
(1,49647856632,1,152912168611,16932079229,46918764,"d84a0bfac1275b3320f0da8acf06490e6b6b8593e02c701d78fcd74d21af4b4e"),
(2,49600048186,2,152840695722,16924040787,47028124,"f136cf7d35f1d6b504f1d8718114ad0ce033d96ece7b2538037a937e1adaecb3"),
(3,49600048186,2,152840696418,16923685931,46862168,"6f0d0887301df8463ac7f009113ba7b9a11a4f7fa216014d1b7b9e80f1c9ef88"),
(4,49600048186,1,152740609397,16911563315,45762987,"65ae9b44aea0f0127084813ac800d0d88ad4eb2d7e98cefb9598ae4ca9302b43"),
(5,49600048186,1,152740609301,16913037100,46774306,"8e6959ec6dfd60f0a9eb1663d1070f710600e38a4920a4ed1a37b85cf344f1d7"),
(6,49600048186,1,152740608896,16913266317,46822943,"13d0dda7aa33b088ad2384e5b6870b6e348b3cb76520e0df509e13accf81817c"),
(7,49600048186,1,152740609108,16911339227,46718859,"ee1050bcee3fff56f3fed803f22d1c0cb72ddd99fdcd14f2a0b9a73852a1886b"),
]
AXROOT="diagnostics.Fixed52ColorPartitionFull."
AXNS="FCP.BFSSFixed52ColorPartitionFull."
BIN=".lake/build/lib/lean/"
ALLOW={"propext","Classical.choice","Quot.sound"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def api(path):
    return json.loads(subprocess.check_output(["gh","api",path],text=True))


def exact_job(run_id,attempt,job_id,candidate,name,steps):
    repo=os.environ["GITHUB_REPOSITORY"]
    r=api(f"repos/{repo}/actions/runs/{run_id}")
    assert r["head_sha"]==candidate and r["status"]=="completed"
    j=api(f"repos/{repo}/actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100")["jobs"]
    found=[x for x in j if x["id"]==job_id]
    assert len(found)==1 and found[0]["name"]==name and found[0]["conclusion"]=="success",(run_id,attempt,job_id)
    actual={s["name"]:s["conclusion"] for s in found[0]["steps"]}
    assert all(actual.get(s)=="success" for s in steps)


def download(e,run_id,aid,size,h,name):
    repo=os.environ["GITHUB_REPOSITORY"]
    a=api(f"repos/{repo}/actions/artifacts/{aid}")
    assert a["name"]==name and a["workflow_run"]["id"]==run_id and not a["expired"]
    assert a["size_in_bytes"]==size and a["digest"]=="sha256:"+h
    assert re.fullmatch(r"[0-9a-f]{64}",h)
    p=e/f"{aid}.zip"
    assert not p.exists()
    subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","3","--max-time","600",
        "-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: application/vnd.github+json",
        f"https://api.github.com/repos/{repo}/actions/artifacts/{aid}/zip","-o",str(p)],check=True)
    assert p.stat().st_size==size and digest(p)==h
    return p


def safe_zip(p):
    z=zipfile.ZipFile(p)
    infos=z.infolist()
    assert len(infos)==len({i.filename for i in infos})
    assert sum(i.file_size for i in infos)<8_000_000_000
    for i in infos:
        q=PurePosixPath(i.filename)
        assert q.parts and not q.is_absolute() and ".." not in q.parts
        assert not stat.S_ISLNK(i.external_attr>>16)
    return z


def read_hashes(s):
    out={}
    for l in s.splitlines():
        h,p=l.split()
        assert re.fullmatch(r"[0-9a-f]{64}",h) and p not in out
        assert p.startswith(BIN) and ".." not in PurePosixPath(p).parts
        out[p]=h
    return out


def restore_binary(e,rel,h,data,union):
    assert rel.startswith(BIN) and ".." not in PurePosixPath(rel).parts
    assert sha(data)==h
    dst=Path("lean")/rel
    copy=e/"compiled"/rel
    if rel in union:
        assert union[rel]==h==digest(dst)==digest(copy)
    else:
        assert not dst.exists() and not copy.exists(),dst
        dst.parent.mkdir(parents=True,exist_ok=True)
        copy.parent.mkdir(parents=True,exist_ok=True)
        dst.write_bytes(data)
        copy.write_bytes(data)
        union[rel]=h


def source(e,mod,data):
    p=Path("lean")/(mod.replace(".","/")+".lean")
    if p.exists():
        assert p.read_bytes()==data,p
    else:
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(data)
    c=e/"sources"/p
    if c.exists():
        assert c.read_bytes()==data
    else:
        c.parent.mkdir(parents=True,exist_ok=True)
        c.write_bytes(data)


def source_pins(z,candidate,e):
    assert z.read("tested-sha.txt").decode().strip()==candidate
    for n in ("environment-sha256.txt","mathlib-pins.log"):
        assert z.read(n)==(e/n).read_bytes()
    lines=z.read("tested-blobs.txt").decode().splitlines()
    for line in lines:
        _,path=line.split("\t")
        assert subprocess.check_output(["git","ls-tree",candidate,"--",path],text=True).strip()==line
        # R3 changed only the R2 recovery script's digest pin; no theorem source changed.
        if not path.endswith("/recover_fixed52_exchange_shards.py"):
            assert subprocess.check_output(["git","ls-tree","HEAD","--",path],text=True).strip()==line
    return len(lines)


def roots_text(s,expected):
    assert not any(b in s for b in ("error:","error(lean.","sorryAx","unsolved goals","unknown identifier"))
    reports=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert [n for n,_ in reports]==expected,(reports,expected)
    for n,ax in reports:
        assert {a.strip() for a in ax.split(",") if a.strip()}<=ALLOW,n


def restore_ba(e,union):
    receipts=[]
    seen=set()
    total=0
    for i,rid,attempt,jid,aid,size,h in BA:
        cand=R3 if i==1 else R2
        label="r3" if i==1 else "r2"
        exact_job(rid,attempt,jid,cand,f"fixed52ba_{label} ({i})",
                  ["Qualify complete recovered shard","Preserve final checkpoint"])
        p=download(e,rid,aid,size,h,f"bfss-fixed52-ba-{label}-{i}-final-{cand}-{attempt}")
        work=e/f"ba-{i}"
        work.mkdir()
        # Exact regeneration, including the already qualified named assembly repair.
        ba.prepare(work,i)
        m,new=ba.manifest(work,i)
        recovery.patch_assembly(work,i,m)
        m,new=ba.manifest(work,i)
        expected={**BASE_EXPECTED,**{f["module"]:f["roots"] for f in new}}
        with safe_zip(p) as z:
            assert source_pins(z,cand,e)==57
            assert z.read("generated/manifest.json")== (work/"generated/manifest.json").read_bytes()
            for f in m["modules"]:
                data=z.read("generated/"+f["path"])
                assert data==(work/"generated"/f["path"]).read_bytes()
                assert sha(data)==f["sha256"]
                source(e,f["module"],data)
            summary=json.loads(z.read("ba-shard-summary.json"))
            assert summary==dict(shard=i,groups=m["groups"],blocks=m["blocks"],records=m["records"],
                candidate=cand,d2Run=49462303135,d2Artifact=16845525366,
                manifestSha256=sha(z.read("generated/manifest.json")),compiledSha256=sha(z.read("compiled-sha256.txt")),
                newModules=len(new),newRoots=ba.COUNTS[i][1],totalModules=len(expected),totalRoots=sum(map(len,expected.values())))
            assert z.read("ba-qualification.log").decode().strip().endswith(ba.SENTINEL)
            status="".join(n+" exit=0\n" for n in expected)
            assert z.read("compile-status.txt").decode()==z.read("replay-status.txt").decode()==status
            hashes=read_hashes(z.read("compiled-sha256.txt").decode())
            required={BIN+n.replace(".","/")+".olean" for n in expected}
            assert required<=set(hashes)<=required|{x+s for x in required for s in (".private",".server")}
            for n,rs in expected.items():
                roots_text(z.read(n+".compile.log").decode(),rs)
                assert "replaying "+n in z.read(n+".replay.log").decode()
                assert re.fullmatch(r"wall_seconds=[0-9.]+ max_rss_kib=\d+ exit=0",z.read(n+"-time.txt").decode().strip())
            for rel,hb in hashes.items():
                restore_binary(e,rel,hb,z.read("compiled/"+rel),union)
        p.unlink()
        assert not seen.intersection(m["blocks"])
        seen.update(m["blocks"])
        total+=m["records"]
        receipts.append(dict(shard=i,run=rid,attempt=attempt,job=jid,artifact=aid,archiveSha256=h,summary=summary))
        print("BB RESTORED BA",i,len(expected),flush=True)
    assert seen==set(range(256)) and total==19136
    assert sum(x["summary"]["newModules"] for x in receipts)==514
    (e/"bb-ba-receipts.json").write_text(json.dumps(receipts,indent=2)+"\n")
    return receipts


def restore_ax(e,union):
    exact_job(AX_RUN,1,151393865475,AX,"fixed52ax_global",
              ["Restore all shard certificates and qualify literal global cancellation","Preserve global assembly evidence even on failure"])
    aid,size,h=AX_ART
    p=download(e,AX_RUN,aid,size,h,f"bfss-fixed52-ax-global-{AX}-1")
    with safe_zip(p) as z:
        assert source_pins(z,AX,e)==43
        assert z.read("ax-global-qualification.log").decode().strip().endswith("BFSS_FIXED52_AX_LITERAL_PLANE01_GLOBAL_STRICT_GREEN")
        native=read_hashes(z.read("compiled-sha256.txt").decode())
        # AX's four auxiliary audit modules are not dependencies of the generated proof.
        # Require byte identity of every common compiled native module.
        common=set(native)&set(union)
        assert len(native)==12 and len(common)==8
        assert all(native[k]==union[k] for k in common)
        joined=json.loads(z.read("joined-manifest.json"))
        assert len(joined)==683
        receipts=json.loads(z.read("joined-receipts.json"))
        assert len(receipts)==8 and all(x["mode"]=="exact-AW-kernel-replayed-bytes" for x in receipts)
        collected={}
        for i in range(8):
            pre=f"shard-{i}/"
            man=json.loads(z.read(pre+"generated-compiled-manifest.json"))
            rec=json.loads(z.read(pre+"ax-receipt.json"))
            assert rec==receipts[i] and rec["shard"]==i
            assert rec["manifestSha256"]==sha(z.read(pre+"generated-compiled-manifest.json"))
            assert z.read(pre+"ax-qualification.log").decode().strip().endswith(f"BFSS_FIXED52_AX_SHARD_BINARY_CUSTODY_GREEN {i}")
            status="".join(n+" exit=0\n" for n in man)
            assert z.read(pre+"generated-compile-status.txt").decode()==status
            # AX used exact byte identity with prior AW replay, not a fresh generated replay.
            assert len(man)==rec["modules"]
            for n,hashes in man.items():
                assert joined[n]==hashes
                assert n.startswith((AXROOT,"diagnostics.Fixed52ColorTemplates."))
                if n.startswith(AXROOT):
                    group,filename=n[len(AXROOT):].split(".")
                    src=pre+f"group-sources/{group}/{filename}.lean"
                else:
                    src=pre+"generated/"+n.rsplit(".",1)[1]+".lean"
                data=z.read(src)
                source(e,n,data)
                s=data.decode()
                ns=re.findall(r"(?m)^namespace (\S+)$",s)
                rs=re.findall(r"(?m)^#print axioms (\S+)$",s)
                assert ns and rs
                roots_text(z.read(pre+n+".compile.log").decode(),[ns[0]+"."+r for r in rs])
                required="lean/"+BIN+n.replace(".","/")+".olean"
                assert required in hashes and set(hashes)<={required+x for x in ("",".private",".server")}
                for path,hb in hashes.items():
                    rel=path.removeprefix("lean/")
                    restore_binary(e,rel,hb,z.read(pre+"compiled/"+rel),union)
                if n in collected:
                    assert collected[n]==hashes
                collected[n]=hashes
        assert collected==joined
        for name,rs in [("GlobalAssembly",["all_blocks_checked","all_blocks_covered","literal_plane01_zero"]),
                        ("GlobalConsumer",["literal_plane01_vector_zero"])]:
            n=AXROOT+name
            source(e,n,z.read(name+".lean"))
            roots_text(z.read(n+".compile.log").decode(),[AXNS+name+"."+r for r in rs])
            assert "replaying "+n in z.read(n+".replay.log").decode()
            data=z.read("global-binaries/"+name+".olean")
            restore_binary(e,BIN+n.replace(".","/")+".olean",sha(data),data,union)
    p.unlink()
    (e/"bb-ax-receipt.json").write_text(json.dumps(dict(run=AX_RUN,artifact=aid,archiveSha256=h,
        modules=683,globalModules=2,commonNativeModules=len(common)),indent=2)+"\n")
    print("BB RESTORED AX",685,flush=True)


def global_source(e,receipts):
    groups=[r["summary"]["blocks"] for r in receipts]
    blocks=[b for g in groups for b in g]
    assert sorted(blocks)==list(range(256))
    lit=lambda a:"["+", ".join(map(str,a))+"]"
    head="\nset_option autoImplicit false\nset_option warningAsError true\nset_option maxRecDepth 4096\n\n"
    opens="open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedColor\n\n"
    ns=NS+"GlobalExchange"
    name=ROOT+"GlobalExchange"
    s="".join(f"import {ROOT}Shard{i}\n" for i in range(8))
    s+=f"import {AXROOT}GlobalAssembly\n"+head+f"namespace {ns}\n"+opens
    s+="private def Invariant (bs : List (Fin 256)) : Prop :=\n"
    s+="  ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =\n"
    s+="    exchangeSign m * recordSum m.val (exchangeGroupRecords bs)\n\n"
    s+="private theorem append_invariant (bs cs : List (Fin 256))\n"
    s+="    (hb : Invariant bs) (hc : Invariant cs) : Invariant (bs ++ cs) := by\n"
    s+="  unfold Invariant exchangeGroupRecords at *\n  intro m\n"
    s+="  rw [List.flatMap_append, recordSum_append_color, recordSum_append_color, hb m, hc m, mul_add]\n\n"
    bnames=[f"{NS}Shard{i}.blocks" for i in range(8)]
    for i in range(8):
        s+=f"private theorem local{i} : Invariant {bnames[i]} := {NS}Shard{i}.shard_exchange\n\n"
    expr=[""]*8
    expr[7]=bnames[7]
    for i in reversed(range(7)):
        expr[i]=f"({bnames[i]} ++ {expr[i+1]})"
    s+=f"def allBlocks : List (Fin 256) := {expr[0]}\n\n"
    s+="section\nattribute [local irreducible] Invariant\n\n"
    s+=f"private theorem suffix7 : Invariant {expr[7]} := local7\n\n"
    for i in reversed(range(7)):
        s+=f"private theorem suffix{i} : Invariant {expr[i]} :=\n"
        s+=f"  append_invariant {bnames[i]} {expr[i+1]} local{i} suffix{i+1}\n\n"
    s+="private theorem assembled : Invariant allBlocks := suffix0\n\nend\n\n"
    s+="theorem all_blocks_covered : allBlocks.Perm (List.finRange 256) := by\n"
    s+=f"  change ({lit(blocks)} : List (Fin 256)).Perm (List.finRange 256)\n  decide +kernel\n\n"
    s+="#print axioms all_blocks_covered\n\n"
    s+="theorem all_records_exchange (m : Occupation) :\n"
    s+="    recordSum (exchangeMask m).val (exchangeGroupRecords allBlocks) =\n"
    s+="      exchangeSign m * recordSum m.val (exchangeGroupRecords allBlocks) := assembled m\n\n"
    s+="#print axioms all_records_exchange\n\n"
    s+="private theorem source_sum (t : Occupation) :\n"
    s+="    recordSum t.val (exchangeGroupRecords allBlocks) = seedCoefficient t.val := by\n"
    s+="  unfold exchangeGroupRecords\n"
    s+="  rw [recordSum_perm_color t.val (all_blocks_covered.flatMap_right colorSourceBlock)]\n"
    s+=f"  exact colorSourceAll_sum t {AXNS}GlobalAssembly.all_blocks_checked\n\n"
    s+="theorem frozen_signed_exchange (m : Occupation) :\n"
    s+="    seedCoefficient (exchangeMask m).val = exchangeSign m * seedCoefficient m.val := by\n"
    s+="  calc\n    _ = recordSum (exchangeMask m).val (exchangeGroupRecords allBlocks) := (source_sum (exchangeMask m)).symm\n"
    s+="    _ = exchangeSign m * recordSum m.val (exchangeGroupRecords allBlocks) := all_records_exchange m\n"
    s+="    _ = _ := congrArg (fun x : ℤ => exchangeSign m * x) (source_sum m)\n\n"
    s+="#print axioms frozen_signed_exchange\n\n"
    s+="theorem literal_plane02_zero (m : Occupation) :\n"
    s+="    packedColorPlane (0 : Fin 3) (2 : Fin 3) (integerPacked (fun t => seedCoefficient t.val)) m = 0 :=\n"
    s+=f"  packedPlane02_zero_of_signed_exchange (fun t => seedCoefficient t.val) frozen_signed_exchange {AXNS}GlobalAssembly.literal_plane01_zero m\n\n"
    s+="#print axioms literal_plane02_zero\n\n"
    s+=f"end {ns}\n"
    consumer=ROOT+"GlobalConsumer"
    cns=NS+"GlobalConsumer"
    c=f"import {name}\nimport {AXROOT}GlobalConsumer\nimport diagnostics.BFSSFixed52ColorSignedExchangeAudit\n"
    c+=head+f"namespace {cns}\n"+opens
    vec=lambda k:f"packedColorPlane (0 : Fin 3) ({k} : Fin 3) (integerPacked (fun t => seedCoefficient t.val))"
    c+=f"theorem literal_plane02_vector_zero : {vec(2)} = 0 :=\n"
    c+=f"  FCP.BFSSFixed52Independent.literal_plane02_of_signed_exchange {ns}.frozen_signed_exchange {AXNS}GlobalConsumer.literal_plane01_vector_zero\n\n"
    c+="#print axioms literal_plane02_vector_zero\n\n"
    c+=f"theorem literal_two_planes_zero : {vec(1)} = 0 ∧ {vec(2)} = 0 :=\n"
    c+=f"  ⟨{AXNS}GlobalConsumer.literal_plane01_vector_zero, literal_plane02_vector_zero⟩\n\n"
    c+="#print axioms literal_two_planes_zero\n\n"
    c+=f"end {cns}\n"
    return [(name,s,[ns+"."+r for r in ("all_blocks_covered","all_records_exchange","frozen_signed_exchange","literal_plane02_zero")]),
            (consumer,c,[cns+"."+r for r in ("literal_plane02_vector_zero","literal_two_planes_zero")])]


def restore(e):
    union=read_hashes((e/"compiled-sha256.txt").read_text())
    assert len(union)==18
    for p,h in union.items():
        assert digest(Path("lean")/p)==digest(e/"compiled"/p)==h
    receipts=restore_ba(e,union)
    assert len([p for p in union if p.endswith(".olean")])==532
    restore_ax(e,union)
    assert len([p for p in union if p.endswith(".olean")])==1217
    (e/"bb-restored-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
    for n,s,rs in global_source(e,receipts):
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
        source(e,n,s.encode())
    print("BFSS_FIXED52_BB_RESTORED_EXACT_CLOSURE_GREEN",flush=True)


def qualify(e):
    union=json.loads((e/"bb-restored-hashes.json").read_text())
    receipts=json.loads((e/"bb-ba-receipts.json").read_text())
    for mod,s,roots in global_source(e,receipts):
        rel=Path(mod.replace(".","/")+".lean")
        assert (Path("lean")/rel).read_text()==s
        out=Path(BIN)/rel.with_suffix(".olean")
        dst=Path("lean")/out
        assert not dst.exists()
        dst.parent.mkdir(parents=True,exist_ok=True)
        run(["/usr/bin/time","-f","wall_seconds=%e max_rss_kib=%M exit=%x","-o",str(e/(mod+"-time.txt")),
             "timeout","--kill-after=10s","300s","lake","env","lean","-R",".","-DElab.async=false",
             "-DautoImplicit=false","-DwarningAsError=true","-o",str(out),str(rel)],e/(mod+".compile.log"),"lean")
        check_roots(e/(mod+".compile.log"),roots)
        h=digest(dst)
        run(["timeout","--kill-after=10s","300s","lake","env","leanchecker","-v",mod],e/(mod+".replay.log"),"lean")
        assert "replaying "+mod in (e/(mod+".replay.log")).read_text() and digest(dst)==h
        for suff in ("",".private",".server"):
            p=Path(str(dst)+suff)
            if p.exists():
                rel=str(p.relative_to("lean"))
                assert rel not in union
                copy=e/"compiled"/rel
                copy.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(p,copy)
                union[rel]=digest(p)
        print("BB REPLAY PASS",mod,flush=True)
    for p,h in union.items():
        assert digest(Path("lean")/p)==digest(e/"compiled"/p)==h
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bb-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
    print("BFSS_FIXED52_BB_LITERAL_TWO_PLANES_STRICT_GREEN",flush=True)


if __name__=="__main__":
    op,e=sys.argv[1],Path(sys.argv[2]).resolve()
    if op=="restore":
        restore(e)
    elif op=="qualify":
        qualify(e)
    else:
        raise ValueError(op)
