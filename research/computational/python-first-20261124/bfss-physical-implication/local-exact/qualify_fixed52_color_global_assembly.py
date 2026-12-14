"""Restore AW R2's verified proof bytes, then assemble the literal plane-01 zero theorem."""
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import zipfile

import qualify_fixed52_color_partition_shards as aw
from qualify_fixed52_color_template_library import compiled_path, digest, check_roots, run

AW_SHA = "1e6ea81fdd58747ce344c538d9abedc1685a9ada"
AW_RUN = 49152127487
AX_R1_SHA = "065df4af1e2596ba158e7d0b30bdb0ead94a59c3"
AX_R1_RUN = 49190727250
AX_R1_ARTIFACTS = [[16711127819,27251440,"2ed12b801796fae56a6bc0d381fa088ffdc10c7f5f7e142b5a2b43e6996880a4"],[16711241763,29064256,"cee04a522d1a5e49874b9924323d505d6b3e165b68ba74a13cb4279b10cb0b70"],[16710592158,29275708,"e19a9770e2c1866374a42fd77333799b65b95a83865a2c1a910097226491d664"],[16711319636,28785889,"e2af1aad5627759e55761c68a8dfe503ba6eb6d08eb2ee58573c11192f9b6346"],[16712473489,28709832,"bb2ace7c4cd278e878d70221ec800cd7bf6606c4979de312ea946e7b2e8408ca"],[16715156611,29338601,"781a2179f8d2fd2b05faa2eb89ce4137b56dfa1e68db93bc6fe1f5cfd60aa351"],[16714149359,28994671,"b75a399416d2658326dae670dd8ea43bbc7aa18f1df294c28a8c792104ce94d4"],[16714193127,27300875,"9d8fbad55ccdaf91f8390957dda0bca47f7ea79c97bd1737e27118538fd190d2"]]
AW_ARTIFACTS = [[16695817576,1093571,"3654de9985c0e61d596ee4ab1eefb3b0fc1fab9d016c5b3574a721c798a5d88b"],[16697985916,1100494,"1ddee6eec70bac3c6a96efedb6619436785783dc9fc429c7b8fbd41c804ea86e"],[16697051612,1102114,"599073c812fb3de8df27e3702c5020e7821f265360ae5c167a1fcffa7f3c9b1b"],[16698204220,1104538,"6d63076b568bb35fe1a37d2d2bbec4775224beefcfc357a5d2d61717d0d0b31e"],[16699433121,1107699,"8a089c8c517eed8b4587568c278e239478215bebab4d2346e4b49ee277670ff0"],[16701660637,1105417,"a6a3a1f7436ceedf73cbc42f1bf1c4eaf22558f7c489b524bda32e1f977e45d4"],[16702701525,1103777,"29daf1d60afbff76d6752430577926ec8ec7ce72adba44c62068610dcdc3b3dd"],[16702869486,1098307,"3d35c62edaf40c9ad632e46581e9070260b31fccd3a163f33b693d0d4f6f97c1"]]
COUNTS = [(109,361),(112,376),(112,378),(112,376),(112,376),(112,378),(112,376),(109,361)]
AO = Path("lean/diagnostics/Fixed52ColorTemplates")
CURRENT = os.environ.get("GITHUB_SHA", "")
ROOT = "diagnostics.Fixed52ColorPartitionFull."
NS = "FCP.BFSSFixed52ColorPartitionFull."
GLOBAL = ROOT+"GlobalAssembly"
CONSUMER = ROOT+"GlobalConsumer"


def api(path):
    return json.loads(subprocess.check_output(["gh","api",path],text=True))


def archive(artifact_id, size, sha, path, dest):
    assert not path.exists() and not dest.exists()
    assert re.fullmatch(r"[0-9a-f]{64}",sha)
    repo=os.environ["GITHUB_REPOSITORY"]
    subprocess.run(["curl","--fail","--silent","--show-error","--location",
                    "--retry","3","--max-time","180",
                    "-H","Authorization: Bearer "+os.environ["GH_TOKEN"],
                    "-H","Accept: application/vnd.github+json",
                    f"https://api.github.com/repos/{repo}/actions/artifacts/{artifact_id}/zip",
                    "-o",str(path)],check=True)
    assert path.stat().st_size==size and digest(path)==sha
    dest.mkdir()
    with zipfile.ZipFile(path) as z:
        entries=z.infolist()
        assert len(entries)==len({x.filename for x in entries})
        assert sum(x.file_size for x in entries)<2_000_000_000
        for x in entries:
            p=PurePosixPath(x.filename)
            assert p.parts and not p.is_absolute() and ".." not in p.parts
            assert not stat.S_ISLNK(x.external_attr>>16)
            f=dest.joinpath(*p.parts)
            if x.is_dir():
                f.mkdir(parents=True,exist_ok=True)
            else:
                f.parent.mkdir(parents=True,exist_ok=True)
                with z.open(x) as src, f.open("xb") as out:
                    shutil.copyfileobj(src,out)


def jsonfile(path):
    return json.loads(path.read_text())


def native_hashes(e):
    lines=(e/"compiled-sha256.txt").read_text().splitlines()
    assert len(lines)==12
    ret={}
    for line in lines:
        h,rel=line.split()
        assert re.fullmatch(r"[0-9a-f]{64}",h) and rel.startswith(".lake/build/lib/lean/")
        f=Path("lean")/rel
        assert f.is_file() and digest(f)==h
        ret[str(f)]=h
    assert len(ret)==12
    return ret


def status(e, items, kind):
    expect=[m["module"]+" exit=0" for m in items]
    assert (e/f"generated-{kind}-status.txt").read_text().splitlines()==expect


def inventory(e, shard):
    items=aw.modules(e,shard)
    counts=(len(items),sum(len(m["roots"]) for m in items))
    assert counts==COUNTS[shard]
    status(e,items,"compile")
    for m in items:
        check_roots(e/(m["module"]+".compile.log"),m["roots"])
    manifest=jsonfile(e/"generated-compiled-manifest.json")
    assert list(manifest)==[m["module"] for m in items]
    for m in items:
        mod=m["module"]
        f=compiled_path(mod)
        allowed={str(f)+x for x in ("",".server",".private")}
        hashes=manifest[mod]
        assert str(f) in hashes and set(hashes)<=allowed
        for name,h in hashes.items():
            assert re.fullmatch(r"[0-9a-f]{64}",h)
            copy=e/"compiled"/Path(name).relative_to("lean")
            assert copy.is_file() and digest(copy)==h
    return items,manifest


def compare_sources(a,b):
    for name in ("generated","group-sources","raw"):
        files=lambda e:{str(p.relative_to(e/name)):digest(p) for p in (e/name).rglob("*") if p.is_file()}
        assert files(a)==files(b),name


def certify_rebuilt(e, shard):
    aid,size,sha=AW_ARTIFACTS[shard]
    old=e.parent/f"aw-original-{shard}"
    archive(aid,size,sha,e.parent/f"aw-original-{shard}.zip",old)
    compare_sources(e,old)
    items,manifest=inventory(e,shard)
    assert (old/"generated-qualification.log").read_text().strip().endswith(aw.SENTINEL)
    assert (old/"qualification.log").read_text().strip().endswith("BFSS_FIXED52_AV_NATIVE_GROUP_BRIDGE_STRICT_GREEN")
    expect_summary=dict(shard=shard,groups=aw.SHARDS[shard],blocks=32,sectors=299,coordinates=4982,records=2392,
                        modules=COUNTS[shard][0],roots=COUNTS[shard][1],seedBlob=aw.SEED_BLOB,candidate=AW_SHA)
    assert jsonfile(old/"shard-summary.json")==expect_summary
    status(old,items,"compile")
    status(old,items,"replay")
    for m in items:
        check_roots(old/(m["module"]+".compile.log"),m["roots"])
    old_manifest=jsonfile(old/"generated-compiled-manifest.json")
    assert list(old_manifest)==list(manifest)
    native=native_hashes(e)
    assert (e/"qualification.log").read_text().strip().endswith("BFSS_FIXED52_AV_NATIVE_GROUP_BRIDGE_STRICT_GREEN")
    for hashes in manifest.values():
        for name,h in hashes.items():
            assert digest(Path(name))==h
    if manifest==old_manifest and (e/"compiled-sha256.txt").read_bytes()==(old/"compiled-sha256.txt").read_bytes():
        mode="exact-AW-kernel-replayed-bytes"
        print("AX REUSE: every restored generated and native hash equals AW R2",flush=True)
    else:
        mode="fresh-kernel-replay"
        subprocess.run([sys.executable,aw.__file__,"replay",str(e),str(shard)],check=True)
        status(e,items,"replay")
    receipt=dict(shard=shard,candidate=CURRENT,awRun=AW_RUN,awSha=AW_SHA,awArtifact=aid,
                 awArchiveSha256=sha,mode=mode,modules=len(items),roots=COUNTS[shard][1],
                 manifestSha256=digest(e/"generated-compiled-manifest.json"),native=native)
    (e/"ax-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print("BFSS_FIXED52_AX_SHARD_BINARY_CUSTODY_GREEN",shard,flush=True)


def stage_sources(e):
    assert not aw.DIR.exists()
    shutil.copytree(e/"group-sources",aw.DIR)
    AO.mkdir(parents=True,exist_ok=True)
    for f in (e/"generated").glob("*.lean"):
        dst=AO/f.name
        if dst.exists():
            assert dst.read_bytes()==f.read_bytes()
        else:
            shutil.copyfile(f,dst)


def restore(e, shard, union, native, all_hashes):
    stage_sources(e)
    items,manifest=inventory(e,shard)
    aid,_,sha=AW_ARTIFACTS[shard]
    receipt=jsonfile(e/"ax-receipt.json")
    assert receipt==dict(shard=shard,candidate=AX_R1_SHA,awRun=AW_RUN,awSha=AW_SHA,awArtifact=aid,
        awArchiveSha256=sha,mode=receipt["mode"],modules=COUNTS[shard][0],roots=COUNTS[shard][1],
        manifestSha256=digest(e/"generated-compiled-manifest.json"),native=native)
    assert receipt["mode"]=="exact-AW-kernel-replayed-bytes"
    assert native_hashes(e)==native
    assert (e/"ax-qualification.log").read_text().splitlines()[-1]==f"BFSS_FIXED52_AX_SHARD_BINARY_CUSTODY_GREEN {shard}"
    assert (e/"qualification.log").read_text().strip().endswith("BFSS_FIXED52_AV_NATIVE_GROUP_BRIDGE_STRICT_GREEN")
    for item in items:
        mod=item["module"]
        hashes=manifest[mod]
        if mod in all_hashes:
            assert all_hashes[mod]==hashes
        else:
            all_hashes[mod]=hashes
        for name,h in hashes.items():
            dst=Path(name)
            src=e/"compiled"/dst.relative_to("lean")
            if dst.exists():
                assert digest(dst)==h
            else:
                dst.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(src,dst)
                assert digest(dst)==h
    for d in aw.DIR.iterdir():
        assert d.is_dir() and not (union/d.name).exists()
        shutil.move(str(d),union/d.name)
    aw.DIR.rmdir()
    return receipt


def generate_global(e, groups):
    owners={b:g for g,v in groups.items() for b in v["blocks"]}
    assert sorted(owners)==list(range(256))
    gs=sorted(groups)
    blocks=[b for g in gs for b in groups[g]["blocks"]]
    assert sorted(blocks)==list(range(256))
    def lit(xs):
        return "["+", ".join(map(str,xs))+"]"
    imports="".join(f"import {ROOT}G{g:03d}.Assembly\n" for g in gs)
    head=("\nset_option autoImplicit false\nset_option warningAsError true\n"
          "set_option maxRecDepth 4096\n\n")
    open_names="open FCP.BFSSFixed52 FCP.BFSSMSYPackedColor OAI.BFSSQuantum\n\n"
    body=imports+head+"namespace "+NS+"GlobalAssembly\n"+open_names
    body+="def allGroups : List Plane01SourceGroup := [\n  "+",\n  ".join(f"{NS}G{g:03d}.qualifiedGroup" for g in gs)+"\n]\n\n"
    body+="""private theorem checked_cons (b : Fin 256) {bs : List (Fin 256)}
    (h : blockCheck b.val = true)
    (ht : ∀ c ∈ bs, blockCheck c.val = true) :
    ∀ c ∈ b :: bs, blockCheck c.val = true := by
  intro c hc
  rcases List.mem_cons.mp hc with he | he
  · subst c
    exact h
  · exact ht c he

private theorem checked_nil : ∀ c ∈ ([] : List (Fin 256)), blockCheck c.val = true := by
  simp

private theorem checked_append {bs cs : List (Fin 256)}
    (hbs : ∀ b ∈ bs, blockCheck b.val = true)
    (hcs : ∀ b ∈ cs, blockCheck b.val = true) :
    ∀ b ∈ bs ++ cs, blockCheck b.val = true := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact hbs b h
  · exact hcs b h

"""
    for k in range(8):
        bs=list(range(32*k,32*k+32))
        body+=f"private theorem checked{k} : ∀ b ∈ ({lit(bs)} : List (Fin 256)), blockCheck b.val = true :=\n"
        proof="checked_nil"
        for b in reversed(bs):
            proof=f"checked_cons {b} {NS}G{owners[b]:03d}.block{b:03d}_checked ({proof})"
        body+="  "+proof+"\n\n"
    joined="checked7"
    for k in reversed(range(7)):
        joined=f"checked_append checked{k} ({joined})"
    body+="theorem all_blocks_checked (b : Fin 256) : blockCheck b.val = true := by\n"
    body+=f"  have he : List.finRange 256 = ({lit(range(256))} : List (Fin 256)) := by decide +kernel\n"
    body+="  have hm := List.mem_finRange b\n  rw [he] at hm\n"
    body+=f"  exact ({joined}) b hm\n\n#print axioms all_blocks_checked\n\n"
    body+="theorem all_blocks_covered : (allGroups.flatMap Plane01SourceGroup.blocks).Perm (List.finRange 256) := by\n"
    body+=f"  change ({lit(blocks)} : List (Fin 256)).Perm (List.finRange 256)\n  decide +kernel\n\n#print axioms all_blocks_covered\n\n"
    statement="""    packedColorPlane (0 : Fin 3) (1 : Fin 3)
      (integerPacked (fun t => seedCoefficient t.val))"""
    body+=f"theorem literal_plane01_zero (m : Occupation) :\n{statement} m = 0 :=\n  packedPlane01_zero_of_groups allGroups all_blocks_checked all_blocks_covered m\n\n#print axioms literal_plane01_zero\n\nend {NS}GlobalAssembly\n"
    consume=f"import {GLOBAL}\n"+head+"namespace "+NS+"GlobalConsumer\n"+open_names
    consume+=f"theorem literal_plane01_vector_zero :\n{statement} = 0 := by\n  apply PiLp.ext\n  intro m\n  change (packedColorPlane (0 : Fin 3) (1 : Fin 3)\n    (integerPacked (fun t => seedCoefficient t.val))) m = 0\n  exact {NS}GlobalAssembly.literal_plane01_zero m\n\n#print axioms literal_plane01_vector_zero\n\nend {NS}GlobalConsumer\n"
    for mod,s,roots in [(GLOBAL,body,["all_blocks_checked","all_blocks_covered","literal_plane01_zero"]),
                         (CONSUMER,consume,["literal_plane01_vector_zero"])]:
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
        f=Path("lean")/(mod.replace(".","/")+".lean")
        assert not f.exists()
        f.write_text(s)
        (e/f.name).write_text(s)
        out=compiled_path(mod)
        assert not out.exists()
        out.parent.mkdir(parents=True,exist_ok=True)
        log=e/(mod+".compile.log")
        run(["timeout","--kill-after=10s","300s","lake","env","lean","-R",".","-DElab.async=false",
             "-DautoImplicit=false","-DwarningAsError=true","-o",str(out.relative_to("lean")),
             str(f.relative_to("lean"))],log)
        check_roots(log,[NS+mod.rsplit(".",1)[1]+"."+r for r in roots])
        h=digest(out)
        run(["timeout","--kill-after=10s","300s","lake","env","leanchecker","-v",mod],e/(mod+".replay.log"))
        assert digest(out)==h
        dst=e/"global-binaries"/out.name
        dst.parent.mkdir(exist_ok=True)
        shutil.copyfile(out,dst)
        assert digest(dst)==h


def assemble(e):
    native=native_hashes(e)
    groups,_=aw.independent_inventory()
    repo=os.environ["GITHUB_REPOSITORY"]
    historical=api(f"repos/{repo}/actions/runs/{AX_R1_RUN}")
    assert historical["head_sha"]==AX_R1_SHA and historical["run_attempt"]==1
    assert historical["status"]=="completed" and historical["conclusion"]=="failure"
    jobs=api(f"repos/{repo}/actions/runs/{AX_R1_RUN}/attempts/1/jobs?per_page=100")["jobs"]
    assert len(jobs)==9
    for i in range(8):
        matches=[j for j in jobs if j["name"]==f"fixed52ax_build ({i})"]
        assert len(matches)==1 and matches[0]["conclusion"]=="success"
    result=api(f"repos/{repo}/actions/runs/{AX_R1_RUN}/artifacts?per_page=100")
    names={f"bfss-fixed52-ax-shard-{i}-{AX_R1_SHA}-1":i for i in range(8)}
    entries=[a for a in result["artifacts"] if a["name"] in names]
    assert len(entries)==8 and {a["name"] for a in entries}==set(names)
    union=e/"joined-group-sources"
    union.mkdir()
    receipts=[]
    hashes={}
    for a in sorted(entries,key=lambda x:names[x["name"]]):
        shard=names[a["name"]]
        aid,size,sha=AX_R1_ARTIFACTS[shard]
        assert not a["expired"] and (a["id"],a["size_in_bytes"],a["digest"])==(aid,size,"sha256:"+sha)
        dest=e/f"shard-{shard}"
        archive(aid,size,sha,e/f"shard-{shard}.zip",dest)
        receipts.append(restore(dest,shard,union,native,hashes))
    assert len(hashes)==683
    assert {p.name for p in union.iterdir()}=={f"G{g:03d}" for g in groups}
    assert len(list(union.rglob("Assembly.lean")))==72
    shutil.copytree(union,aw.DIR)
    (e/"joined-manifest.json").write_text(json.dumps(hashes,indent=2)+"\n")
    (e/"joined-receipts.json").write_text(json.dumps(receipts,indent=2)+"\n")
    generate_global(e,groups)
    for hs in hashes.values():
        for path,h in hs.items():
            assert digest(Path(path))==h
    assert native_hashes(e)==native
    assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==CURRENT
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    print("BFSS_FIXED52_AX_LITERAL_PLANE01_GLOBAL_STRICT_GREEN",flush=True)


if __name__=="__main__":
    e=Path(sys.argv[2]).resolve()
    if sys.argv[1]=="certify":
        certify_rebuilt(e,int(sys.argv[3]))
    elif sys.argv[1]=="assemble":
        assemble(e)
    else:
        raise ValueError(sys.argv[1])
