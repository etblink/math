"""BA R2: preserve exact local proof bytes and repair only shard assembly."""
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
from qualify_fixed52_exchange_shards import BASE_EXPECTED, ROOT, NS, digest, check_roots, check_prefix, manifest, run

R1_RUN=49571096965
R1_SHA="65af39219c60b4a9385575f51090f013e230da68"
R1_JOBS=[152636576552,152636576675,152636576940,152636576736,152636577054,152636576935,152636576125,152636576973]
PINNED={
    0:(16901439650,22106600,"2dc80f722756834df0c746934b4b5c0ef200332c3235d9270c55af575a68afa5",3),
    1:(16904555989,23613289,"d86d11273e82edc6f8225d67c02f33f0eee54ff78e6669760269f17d5f251f13",4),
    2:(16905045346,23669528,"ff7c42b931bdcd186dd42eed11161be516b877783e40fd9a4c4cf158e87d6063",4),
    3:(16903740711,23587030,"eab230be59d6a61862a2225ad3209a43d6d30cf85bf282eb1ed507a2bd340e5e",4)
}


def api(path):
    return json.loads(subprocess.check_output(["gh","api",path],text=True))


def archive(e,shard):
    repo=os.environ["GITHUB_REPOSITORY"]
    hist=api(f"repos/{repo}/actions/runs/{R1_RUN}")
    assert hist["head_sha"]==R1_SHA and hist["run_attempt"]==1
    assert hist["status"]=="completed" and hist["conclusion"]=="failure", "R1 must finish before R2"
    jobs=api(f"repos/{repo}/actions/runs/{R1_RUN}/attempts/1/jobs?per_page=100")["jobs"]
    assert len(jobs)==8 and {j["id"] for j in jobs}==set(R1_JOBS)
    job=next(j for j in jobs if j["id"]==R1_JOBS[shard])
    assert job["name"]==f"fixed52ba ({shard})" and job["status"]=="completed"
    steps={s["name"]:s["conclusion"] for s in job["steps"]}
    if shard in PINNED:
        aid,size,h,stage=PINNED[shard]
        label=f"tranche{stage}"
        assert steps[f"Preserve {label} checkpoint"]=="success"
    else:
        # The second wave was still running when R2 was authored. Select
        # its latest successfully uploaded cumulative checkpoint at dispatch.
        labels=[f"tranche{i}" for i in reversed(range(5))]+["generated"]
        label=next(k for k in labels if steps.get(f"Preserve {k} checkpoint")=="success")
        data=api(f"repos/{repo}/actions/runs/{R1_RUN}/artifacts?per_page=100")
        assert data["total_count"]<=100
        name=f"bfss-fixed52-ba-{shard}-{label}-{R1_SHA}-1"
        matches=[a for a in data["artifacts"] if a["name"]==name]
        assert len(matches)==1 and not matches[0]["expired"]
        a=matches[0]
        aid,size,h=a["id"],a["size_in_bytes"],a["digest"].removeprefix("sha256:")
    a=api(f"repos/{repo}/actions/artifacts/{aid}")
    assert a["name"]==f"bfss-fixed52-ba-{shard}-{label}-{R1_SHA}-1"
    assert a["workflow_run"]["id"]==R1_RUN and not a["expired"]
    assert a["size_in_bytes"]==size and a["digest"]=="sha256:"+h
    assert re.fullmatch(r"[0-9a-f]{64}",h) and 0<size<100_000_000
    p=e/"ba-r1-checkpoint.zip"
    assert not p.exists()
    subprocess.run(["curl","--fail","--silent","--show-error","--location",
        "--retry","3","--max-time","300","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],
        "-H","Accept: application/vnd.github+json",
        f"https://api.github.com/repos/{repo}/actions/artifacts/{aid}/zip","-o",str(p)],check=True)
    assert p.stat().st_size==size and digest(p)==h
    return p,dict(run=R1_RUN,candidate=R1_SHA,job=job["id"],artifact=aid,sha256=h,size=size,checkpoint=label)


def patch_assembly(e,shard,m):
    f=m["modules"][-1]
    assert f["module"]==ROOT+f"Shard{shard}"
    p=Path(f["path"])
    old=p.read_text()
    assert old==(e/"generated"/p).read_text()
    marker="\ndef blocks : List (Fin 256) := "
    assert old.count(marker)==1
    prefix,tail=old.split(marker)
    blocks,rest=tail.split("\n",1)
    groups=m["groups"]
    gl=lambda g:"["+", ".join(map(str,g))+"]"
    assert blocks==gl(m["blocks"])
    start="\ntheorem shard_exchange : "
    statement,proof=rest.split(" := by\n  exact ",1)
    assert statement.startswith(start) and proof.count("\n#print axioms shard_exchange\n")==1
    ending="\n#print axioms shard_exchange\n"+proof.split("\n#print axioms shard_exchange\n",1)[1]
    assert ending.strip().endswith("end "+NS+f"Shard{shard}")
    # Keep the 18 individual orbit proofs and their append lemma intact.
    # Use an opaque local predicate only during list-level composition,
    # so unification does not normalize the source record sums.
    out=prefix+marker+blocks+"\n\n"
    out+="private def ExchangeInvariant (bs : List (Fin 256)) : Prop :=\n"
    out+="  ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =\n"
    out+="    exchangeSign m * recordSum m.val (exchangeGroupRecords bs)\n\n"
    out+="private theorem invariant_append_named (bs cs : List (Fin 256))\n"
    out+="    (hb : ExchangeInvariant bs) (hc : ExchangeInvariant cs) :\n"
    out+="    ExchangeInvariant (bs ++ cs) := by\n"
    out+="  unfold ExchangeInvariant at *\n  exact invariant_append bs cs hb hc\n\n"
    for i,g in enumerate(groups):
        out+=f"private theorem namedOrbit{i} : ExchangeInvariant {gl(g)} := orbit{i}\n\n"
    out+="section\nattribute [local irreducible] ExchangeInvariant\n\n"
    n=len(groups)
    out+=f"private theorem suffix{n-1} : ExchangeInvariant {gl(groups[-1])} := namedOrbit{n-1}\n\n"
    for i in reversed(range(n-1)):
        rest_blocks=[b for g in groups[i+1:] for b in g]
        whole=groups[i]+rest_blocks
        out+=f"private theorem suffix{i} : ExchangeInvariant {gl(whole)} := by\n"
        out+=f"  exact invariant_append_named {gl(groups[i])} {gl(rest_blocks)} namedOrbit{i} suffix{i+1}\n\n"
    out+="private theorem assembled : ExchangeInvariant blocks := suffix0\n\nend\n"
    out+=statement+" := assembled\n"+ending
    assert re.findall(r"(?m)^#print axioms (\S+)$",out)==["shard_exchange"]
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",out)
    (e/"r1-assembly.lean").write_text(old)
    p.write_text(out)
    (e/"generated"/p).write_text(out)
    f["sha256"]=digest(p)
    mp=e/"generated/manifest.json"
    (e/"r1-manifest.json").write_bytes(mp.read_bytes())
    mp.write_text(json.dumps(m,indent=2,ensure_ascii=False)+"\n")
    manifest(e,shard)


def recover(e,shard):
    # Regenerate the old exact source twice under the unmodified BA R1 generator.
    ba.prepare(e,shard)
    m,new=manifest(e,shard)
    local=new[:-1]
    assert new[-1]["module"]==ROOT+f"Shard{shard}"
    expected={**BASE_EXPECTED,**{f["module"]:f["roots"] for f in new}}
    ordered=list(expected)
    check_prefix(e,list(BASE_EXPECTED))
    p,receipt=archive(e,shard)
    with zipfile.ZipFile(p) as z:
        names=z.namelist()
        assert len(names)==len(set(names))
        assert sum(i.file_size for i in z.infolist())<300_000_000
        for i in z.infolist():
            q=PurePosixPath(i.filename)
            assert q.parts and not q.is_absolute() and ".." not in q.parts
            assert not stat.S_ISLNK(i.external_attr>>16)
        read=lambda n:z.read(n).decode()
        assert read("tested-sha.txt").strip()==R1_SHA
        for n in ("environment-sha256.txt","mathlib-pins.log"):
            assert z.read(n)==(e/n).read_bytes()
        historical=read("tested-blobs.txt").splitlines()
        assert len(historical)==56 and set(historical)<set((e/"tested-blobs.txt").read_text().splitlines())
        for line in historical:
            _,path=line.split("\t")
            assert subprocess.check_output(["git","ls-tree","HEAD","--",path],text=True).strip()==line
        assert z.read("generated/manifest.json")== (e/"generated/manifest.json").read_bytes()
        for f in m["modules"]:
            assert z.read("generated/"+f["path"])==(e/"generated"/f["path"]).read_bytes()
        cs=read("compile-status.txt").splitlines()
        rs=read("replay-status.txt").splitlines()
        assert cs==[n+" exit=0" for n in ordered[:len(cs)]]
        assert rs==[n+" exit=0" for n in ordered[:len(rs)]]
        assert len(BASE_EXPECTED)<=len(rs)<=len(cs)<=len(ordered)
        # Never restore the old failed assembly or a merely compiled module.
        count=min(len(rs)-len(BASE_EXPECTED),len(local))
        if shard in PINNED:
            assert count==len(local)
        restore_names=ordered[:len(BASE_EXPECTED)+count]
        allowed={".lake/build/lib/lean/"+n.replace(".","/")+".olean" for n in ordered[:len(cs)]}
        hashes={}
        for line in read("compiled-sha256.txt").splitlines():
            h,rel=line.split()
            assert rel not in hashes and re.fullmatch(r"[0-9a-f]{64}",h)
            assert rel in allowed or any(rel==x+s for x in allowed for s in (".private",".server"))
            hashes[rel]=h
        assert allowed<=set(hashes)
        base_hashes={p:h for h,p in (l.split() for l in (e/"compiled-sha256.txt").read_text().splitlines())}
        for mod in restore_names:
            roots=expected[mod]
            prefix=".lake/build/lib/lean/"+mod.replace(".","/")+".olean"
            for suffix in ("",".private",".server"):
                rel=prefix+suffix
                if rel not in hashes:
                    assert suffix
                    continue
                h=hashes[rel]
                data=z.read("compiled/"+rel)
                assert hashlib.sha256(data).hexdigest()==h
                dst=Path("lean")/rel
                if mod in BASE_EXPECTED:
                    assert base_hashes[rel]==h==digest(dst)==digest(e/"compiled"/rel)
                else:
                    assert not dst.exists()
                    dst.parent.mkdir(parents=True,exist_ok=True)
                    dst.write_bytes(data)
                    copy=e/"compiled"/rel
                    copy.parent.mkdir(parents=True,exist_ok=True)
                    copy.write_bytes(data)
                    with (e/"compiled-sha256.txt").open("a") as out:
                        out.write(f"{h}  {rel}\n")
            for suffix in (".compile.log",".replay.log","-time.txt"):
                n=mod+suffix
                if mod not in BASE_EXPECTED:
                    (e/n).write_bytes(z.read(n))
                else:
                    assert (e/n).read_bytes()==z.read(n)
            check_roots(e/(mod+".compile.log"),roots)
            assert "replaying "+mod in (e/(mod+".replay.log")).read_text()
            assert re.fullmatch(r"wall_seconds=[0-9.]+ max_rss_kib=\d+ exit=0",(e/(mod+"-time.txt")).read_text().strip())
            if mod not in BASE_EXPECTED:
                for phase in ("compile","replay"):
                    with (e/(phase+"-status.txt")).open("a") as out:
                        out.write(mod+" exit=0\n")
    check_prefix(e,restore_names)
    patch_assembly(e,shard,m)
    receipt.update(restoredLocalModules=count,restoredLocalRoots=sum(len(expected[x]) for x in restore_names if x not in BASE_EXPECTED),
                   remaining=len(new)-count,manifestSha256=digest(e/"generated/manifest.json"))
    (e/"ba-r1-recovery.json").write_text(json.dumps(receipt,indent=2)+"\n")
    with open(os.environ["GITHUB_OUTPUT"],"a") as out:
        out.write(f"remaining={receipt['remaining']}\n")
    print("BA R2 RESTORED EXACT LOCAL PROOFS",shard,count,"remaining",receipt["remaining"],flush=True)


def compile_next(e,shard):
    m,new=manifest(e,shard)
    start=len((e/"replay-status.txt").read_text().splitlines())-len(BASE_EXPECTED)
    assert 0<=start<=len(new)
    done=[f["module"] for f in new[:start]]
    check_prefix(e,list(BASE_EXPECTED)+done)
    for f in new[start:start+16]:
        mod=f["module"]
        p=Path(f["path"])
        rel=p.relative_to("lean")
        out=Path(".lake/build/lib/lean")/rel.with_suffix(".olean")
        dst=Path("lean")/out
        assert not dst.exists()
        dst.parent.mkdir(parents=True,exist_ok=True)
        run(["free","-m"],e/(mod+".memory.log"))
        run(["/usr/bin/time","-f","wall_seconds=%e max_rss_kib=%M exit=%x","-o",str(e/(mod+"-time.txt")),
            "timeout","--kill-after=10s","300s","stdbuf","-oL","-eL","lake","env","lean","-R",".",
            "-DElab.async=false","-DautoImplicit=false","-DwarningAsError=true","-o",str(out),str(rel)],e/(mod+".compile.log"),"lean")
        check_roots(e/(mod+".compile.log"),f["roots"])
        assert dst.is_file() and dst.stat().st_size>0
        hs={}
        for suffix in ("",".server",".private"):
            d=Path(str(dst)+suffix)
            if d.exists():
                rel=d.relative_to("lean")
                h=digest(d)
                c=e/"compiled"/rel
                c.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(d,c)
                assert digest(c)==h
                hs[d]=h
                with (e/"compiled-sha256.txt").open("a") as outlog:
                    outlog.write(f"{h}  {rel}\n")
        with (e/"compile-status.txt").open("a") as outlog:
            outlog.write(mod+" exit=0\n")
        run(["timeout","--kill-after=10s","300s","lake","env","leanchecker","-v",mod],e/(mod+".replay.log"),"lean")
        assert "replaying "+mod in (e/(mod+".replay.log")).read_text()
        assert all(digest(p)==h for p,h in hs.items())
        with (e/"replay-status.txt").open("a") as outlog:
            outlog.write(mod+" exit=0\n")
        print("BA REPLAY PASS",mod,flush=True)



if __name__=="__main__":
    op,e,shard=sys.argv[1],Path(sys.argv[2]).resolve(),int(sys.argv[3])
    assert 0<=shard<8
    if op=="recover":
        recover(e,shard)
    elif op=="compile":
        compile_next(e,shard)
    elif op=="qualify":
        ba.qualify(e,shard)
    else:
        raise ValueError(op)
