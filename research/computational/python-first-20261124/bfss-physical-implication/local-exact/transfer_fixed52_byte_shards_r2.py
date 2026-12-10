#!/usr/bin/env python3
"""Bounded same-run proof transfer pilot. Verify source and replay every generated module.

Lean's stock checker is not an independent kernel implementation. The locally
rebuilt pinned imports are the baseline; every transferred generated module
is replayed in dependency order before any final consumer is compiled.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from datetime import datetime, timezone
import sys

import verify_fixed52_byte_shard as verify
import generate_fixed52_byte_shard as generate

SUFFIXES=(".olean",".olean.server",".olean.private")
SHARDS=(0,1)
PREFIX="BFSS_FIXED52_AF"


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def now():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def phase(path):
    n=Path(path).stem
    if re.fullmatch(r"Source\d{3}",n):
        return 0
    if re.fullmatch(r"P\dB\d{3}All",n):
        return 1
    if re.fullmatch(r"P\dB\d{3}Audit",n):
        return 2
    if re.fullmatch(r"P\dR\d{3}Range",n):
        return 3
    raise ValueError(path)


def compiled_names(path):
    return [".lake/build/lib/lean/"+path[:-5]+s for s in SUFFIXES]


def read_receipts(e,modules):
    result={}
    for line in (e/"generated-olean-sha256.txt").read_text().splitlines():
        h,p=line.split("  ",1)
        assert re.fullmatch(r"[0-9a-f]{64}",h) and p not in result
        result[p]=h
    assert set(result)=={compiled_names(m["path"])[0] for m in modules}
    return result


def pack(lean,e,shard):
    assert shard in SHARDS
    assert (e/"shard-id.txt").read_text().strip()==str(shard)
    assert (e/"qualification.log").read_text().strip()==PREFIX+"_TRANSFER_SOURCE_INDEPENDENT_STRICT_GREEN"
    m=json.loads((e/"generated/manifest.json").read_text())
    assert m["shard"]==shard and len(m["modules"])==100
    receipts=read_receipts(e,m["modules"])
    rows=[]
    for module in m["modules"]:
        path=module["path"]
        names=compiled_names(path)
        assert digest(lean/names[0])==receipts[names[0]]
        for n in names:
            src=lean/n
            if src.is_file():
                dst=e/"compiled"/n
                dst.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(src,dst)
                rows.append({"path":n,"sha256":digest(dst)})
    (e/"compiled-manifest.json").write_text(json.dumps(rows,indent=2,sort_keys=True)+"\n")
    print(PREFIX+"_TRANSFER_PACKAGE_READY",flush=True)


def regenerated_source(e,path):
    """Resolve an already byte-verified source using the actual selected shard IDs."""
    candidates=[e/f"regenerated-{shard}"/path for shard in SHARDS]
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    raise FileNotFoundError(f"No regenerated source for {path} in shards {SHARDS}")

def validate(lean,received,e,sha):
    repo=lean.parent
    merged={}
    chosen={}
    for shard in SHARDS:
        p=received/str(shard)
        assert (p/"tested-sha.txt").read_text().strip()==sha
        assert (p/"shard-id.txt").read_text().strip()==str(shard)
        assert (p/"qualification.log").read_text().strip()==PREFIX+"_TRANSFER_SOURCE_INDEPENDENT_STRICT_GREEN"
        assert (p/"mathlib-pins.log").read_text().strip()=="d13f23b723b8a846827a245b89c10fc7d3f11612"
        assert (p/"lean-version.txt").read_bytes()==(e/"lean-version.txt").read_bytes()
        assert (p/"environment-sha256.txt").read_bytes()==(e/"environment-sha256.txt").read_bytes()
        local=e/f"regenerated-{shard}"
        generate.generate(repo,local,shard,False)
        # Do not execute any source or program from the downloaded package.
        assert {x.relative_to(local) for x in local.rglob("*") if x.is_file()}=={
            x.relative_to(p/"generated") for x in (p/"generated").rglob("*") if x.is_file()}
        for x in local.rglob("*"):
            if x.is_file():
                assert x.read_bytes()==(p/"generated"/x.relative_to(local)).read_bytes(),x
        m=json.loads((local/"manifest.json").read_text())
        # Validate original exact source/root reports using the qualified verifier.
        audit=e/f"producer-{shard}-audit"
        audit.mkdir()
        for name in ["generated-status.txt"]+[f"generated-{Path(x['path']).stem}.log" for x in m["modules"]]:
            shutil.copyfile(p/name,audit/name)
        subprocess.run([sys.executable,str(Path(verify.__file__).resolve()),
                        "--repo",str(repo),"--generated",str(local),
                        "--evidence",str(audit),"--shard",str(shard),"--check-logs"],check=True)
        receipts=read_receipts(p,m["modules"])
        rows=json.loads((p/"compiled-manifest.json").read_text())
        bypath={x["path"]:x["sha256"] for x in rows}
        assert len(bypath)==len(rows)
        allowed={n for x in m["modules"] for n in compiled_names(x["path"])}
        assert set(receipts)<=set(bypath)<=allowed
        assert {str(x.relative_to(p/"compiled")) for x in (p/"compiled").rglob("*") if x.is_file()}==set(bypath)
        for n,h in bypath.items():
            assert re.fullmatch(r"[0-9a-f]{64}",h)
            assert digest(p/"compiled"/n)==h
            if n in receipts:
                assert receipts[n]==h
        for x in m["modules"]:
            path=x["path"]
            if path in merged:
                assert merged[path]==x
                # Shared source modules are independently generated identically.
                # Replay the first runner's compiled copy; all consumers are
                # checked against that same canonical copy.
                assert phase(path)==0
                continue
            merged[path]=x
            chosen[path]=(p,bypath)
    paths=sorted(merged,key=lambda p:(phase(p),p))
    assert len(paths)==len({Path(p).stem for p in paths})
    counts=[sum(phase(p)==w for p in paths) for w in range(4)]
    assert counts[1:]==[64,64,16] and counts[0]<=56
    modules={p[:-5].replace("/","."):p for p in paths}
    # Check generated dependency graph before installing any compiled input.
    for p in paths:
        source=regenerated_source(e,p)
        for imp in re.findall(r"(?m)^import (\S+)$",source.read_text()):
            if ".Fixed52Generated." in imp:
                assert imp in modules and phase(modules[imp])<phase(p),(p,imp)
    (e/"merged-manifest.json").write_text(json.dumps([merged[p] for p in paths],indent=2,sort_keys=True)+"\n")
    print(f"Verified two packages, {len(paths)} unique modules, waves={counts}",flush=True)
    return paths,chosen


def replay(lean,received,e,sha):
    paths,chosen=validate(lean,received,e,sha)
    # Only install a wave after all earlier dependencies passed replay.
    # No generated module is compiled or consumed before its wave passes.
    records=[]
    hashes=[]
    for wave in range(4):
        batch=[p for p in paths if phase(p)==wave]
        for path in batch:
            p,bypath=chosen[path]
            for n in compiled_names(path):
                if n in bypath:
                    dst=lean/n
                    assert not dst.exists(),dst
                    dst.parent.mkdir(parents=True,exist_ok=True)
                    shutil.copyfile(p/"compiled"/n,dst)
                    assert digest(dst)==bypath[n]
                    hashes.append(bypath[n]+"  "+n)
        def check(path):
            module=path[:-5].replace("/",".")
            stem=Path(path).stem
            start=now()
            log=e/f"replay-{stem}.log"
            with log.open("wb") as out:
                status=subprocess.run(["timeout","--kill-after=10s","150s","lake","env",
                                       "leanchecker","-v",module],cwd=lean,
                                       stdout=out,stderr=subprocess.STDOUT).returncode
            result=f"module={module} exit={status} start={start} end={now()}"
            print(result,flush=True)
            if status:
                print(log.read_text(errors="replace")[-12000:],flush=True)
            return status,result
        with ThreadPoolExecutor(max_workers=2) as pool:
            results=list(pool.map(check,batch))
        records.extend(r for _,r in results)
        (e/"replay-status.txt").write_text("\n".join(records)+"\n")
        assert all(s==0 for s,_ in results),f"Replay wave {wave} failed"
        print(f"replay_wave={wave} modules={len(batch)} PASS",flush=True)
    (e/"replayed-olean-sha256.txt").write_text("\n".join(hashes)+"\n")
    assert len(records)==len(paths)
    print(PREFIX+"_ALL_TRANSFERRED_MODULES_REPLAYED",flush=True)


def main():
    p=argparse.ArgumentParser()
    p.add_argument("mode",choices=["pack","replay"])
    p.add_argument("--lean",type=Path,required=True)
    p.add_argument("--evidence",type=Path,required=True)
    p.add_argument("--shard",type=int)
    p.add_argument("--received",type=Path)
    p.add_argument("--sha")
    a=p.parse_args()
    if a.mode=="pack":
        pack(a.lean.resolve(),a.evidence.resolve(),a.shard)
    else:
        assert a.received and a.sha and re.fullmatch(r"[0-9a-f]{40}",a.sha)
        replay(a.lean.resolve(),a.received.resolve(),a.evidence.resolve(),a.sha)


if __name__=="__main__":
    main()
