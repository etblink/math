"""Strict, staged expansion of the D2 signed exchange proof. No unqualified native evaluator."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

BASE_EXPECTED = {
  "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorResidual": [
    "FCP.BFSSFixed52.packedAction_eq_arithmeticMajorana",
    "FCP.BFSSFixed52.packedColorPlane_integer_at",
    "FCP.BFSSFixed52.colorPairByte_eq",
    "FCP.BFSSFixed52.colorByteResidual_eq",
    "FCP.BFSSFixed52.templateResidual_scale"
  ],
  "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorPairedSign": [
    "FCP.BFSSFixed52.color_pair_byte_paired",
    "FCP.BFSSFixed52.colorByteResidual_eq_paired",
    "FCP.BFSSFixed52.packedColorPlane_paired_at"
  ],
  "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSectorTransport": [
    "FCP.BFSSFixed52.sectorTwist_square",
    "FCP.BFSSFixed52.sectorTwist_flip",
    "FCP.BFSSFixed52.sectorTwist_pair",
    "FCP.BFSSFixed52.colorPairedResidual_sector",
    "FCP.BFSSFixed52.packedColorPlane_sector_at",
    "FCP.BFSSFixed52.packedColorPlane_sector_zero_of_template"
  ],
  "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorCanonicalSector": [
    "FCP.BFSSFixed52.encodeColorBits_bit",
    "FCP.BFSSFixed52.colorMask_ext",
    "FCP.BFSSFixed52.colorMode_decompose",
    "FCP.BFSSFixed52.mem_colorActiveSites",
    "FCP.BFSSFixed52.canonicalSite_mem",
    "FCP.BFSSFixed52.canonicalSite_image",
    "FCP.BFSSFixed52.canonicalSite_strictMono",
    "FCP.BFSSFixed52.canonicalSite_index",
    "FCP.BFSSFixed52.canonicalIndex_site",
    "FCP.BFSSFixed52.canonicalSectorMask_bit",
    "FCP.BFSSFixed52.canonicalBit_other",
    "FCP.BFSSFixed52.canonicalSector_active",
    "FCP.BFSSFixed52.canonicalSector_qbit",
    "FCP.BFSSFixed52.canonicalSector_predecessor",
    "FCP.BFSSFixed52.canonicalSector_spectator",
    "FCP.BFSSFixed52.canonicalSector_recover",
    "FCP.BFSSFixed52.canonicalSector_injective",
    "FCP.BFSSFixed52.colorSector_universal"
  ],
  "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSparseExtension": [
    "FCP.BFSSFixed52.colorPredecessor_involutive",
    "FCP.BFSSFixed52.colorPredecessor_active",
    "FCP.BFSSFixed52.sector_predecessor_outside",
    "FCP.BFSSFixed52.recordSum_filter_nonzero_color",
    "FCP.BFSSFixed52.sectorExtension_sum",
    "FCP.BFSSFixed52.sectorExtension_on",
    "FCP.BFSSFixed52.sectorExtension_off",
    "FCP.BFSSFixed52.sectorExtension_residual_zero",
    "FCP.BFSSFixed52.colorPairedResidual_add",
    "FCP.BFSSFixed52.colorPairedResidual_zero",
    "FCP.BFSSFixed52.recordSum_append_color",
    "FCP.BFSSFixed52.recordSum_perm_color",
    "FCP.BFSSFixed52.recordAssembly_residual_zero",
    "FCP.BFSSFixed52.packedColorPlane_recordAssembly_zero"
  ],
  "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorExecutableEmitter": [
    "FCP.BFSSFixed52.encodeColorBitsExec_bit",
    "FCP.BFSSFixed52.encodeColorBitsExec_eq",
    "FCP.BFSSFixed52.plane01Layout_image",
    "FCP.BFSSFixed52.plane01Mask_bit",
    "FCP.BFSSFixed52.plane01Mask_active",
    "FCP.BFSSFixed52.plane01Mask_qbit",
    "FCP.BFSSFixed52.plane01Mask_predecessor",
    "FCP.BFSSFixed52.plane01Mask_injective",
    "FCP.BFSSFixed52.plane01Twist_one",
    "FCP.BFSSFixed52.emitPlane01Records_eq",
    "FCP.BFSSFixed52.emitPlane01Records_residual_zero"
  ],
  "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSourceBinding": [
    "FCP.BFSSFixed52.plane01Certificate_residual_zero",
    "FCP.BFSSFixed52.plane01RecordLists_local_zero",
    "FCP.BFSSFixed52.plane01RecordLists_residual_zero",
    "FCP.BFSSFixed52.colorBlockSlice_sum",
    "FCP.BFSSFixed52.plane01BlockRecords_append",
    "FCP.BFSSFixed52.colorSourceBlock_sum",
    "FCP.BFSSFixed52.plane01Block_sorted_perm",
    "FCP.BFSSFixed52.plane01Block_source_coefficient",
    "FCP.BFSSFixed52.packedPlane01_zero_of_block_binding"
  ],
  "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorGroupBinding": [
    "FCP.BFSSFixed52.colorRecordsInBlocks_append",
    "FCP.BFSSFixed52.colorBlockSlice_append",
    "FCP.BFSSFixed52.colorMergeSort_perm",
    "FCP.BFSSFixed52.recordSum_zero_of_no_key",
    "FCP.BFSSFixed52.colorSourceBlock_other",
    "FCP.BFSSFixed52.recordSum_flatMap_color",
    "FCP.BFSSFixed52.colorSourceBlocks_at",
    "FCP.BFSSFixed52.colorGroup_source_eq",
    "FCP.BFSSFixed52.plane01_records_append_zero",
    "FCP.BFSSFixed52.plane01Groups_source",
    "FCP.BFSSFixed52.colorSourceAll_sum",
    "FCP.BFSSFixed52.packedPlane01_zero_of_groups"
  ],
  "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSignedExchange": [
    "FCP.BFSSFixed52.exchangeMode_at",
    "FCP.BFSSFixed52.exchangeMode_involution",
    "FCP.BFSSFixed52.exchangeMask_bit",
    "FCP.BFSSFixed52.exchangeMask_involution",
    "FCP.BFSSFixed52.exchangeMask_xor",
    "FCP.BFSSFixed52.exchangeMask_pred01",
    "FCP.BFSSFixed52.exchangeSign_square",
    "FCP.BFSSFixed52.exchangeSign_invariant",
    "FCP.BFSSFixed52.exchangeSign_pred01",
    "FCP.BFSSFixed52.colorPairedResidual_exchange",
    "FCP.BFSSFixed52.packedPlane02_zero_of_signed_exchange"
  ],
  "diagnostics.BFSSFixed52ColorSignedExchangeAudit": [
    "FCP.BFSSFixed52Independent.literal_plane02_of_signed_exchange"
  ],
  "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ExchangeRecordBinding": [
    "FCP.BFSSFixed52.exchangeMaskExec_eq",
    "FCP.BFSSFixed52.exchangeSignExec_eq",
    "FCP.BFSSFixed52.exchangeRecord_sum",
    "FCP.BFSSFixed52.exchangeGroupCheck_sound",
    "FCP.BFSSFixed52.exchangeGroups_recordSum",
    "FCP.BFSSFixed52.exchangeGroups_flatMap",
    "FCP.BFSSFixed52.frozen_exchange_of_groups"
  ],
  "diagnostics.Fixed52ExchangeChunks.B036": [
    "FCP.BFSSFixed52ExchangeChunks.B036.source_eq",
    "FCP.BFSSFixed52ExchangeChunks.B036.map_eq",
    "FCP.BFSSFixed52ExchangeChunks.B036.source_bounded"
  ],
  "diagnostics.Fixed52ExchangeChunks.B041": [
    "FCP.BFSSFixed52ExchangeChunks.B041.source_eq",
    "FCP.BFSSFixed52ExchangeChunks.B041.map_eq",
    "FCP.BFSSFixed52ExchangeChunks.B041.source_bounded"
  ],
  "diagnostics.Fixed52ExchangeChunks.B050": [
    "FCP.BFSSFixed52ExchangeChunks.B050.source_eq",
    "FCP.BFSSFixed52ExchangeChunks.B050.map_eq",
    "FCP.BFSSFixed52ExchangeChunks.B050.source_bounded"
  ],
  "diagnostics.Fixed52ExchangeChunks.T036": [
    "FCP.BFSSFixed52ExchangeChunks.T036.mapped_perm",
    "FCP.BFSSFixed52ExchangeChunks.T036.block_transport"
  ],
  "diagnostics.Fixed52ExchangeChunks.T041": [
    "FCP.BFSSFixed52ExchangeChunks.T041.mapped_perm",
    "FCP.BFSSFixed52ExchangeChunks.T041.block_transport"
  ],
  "diagnostics.Fixed52ExchangeChunks.T050": [
    "FCP.BFSSFixed52ExchangeChunks.T050.mapped_perm",
    "FCP.BFSSFixed52ExchangeChunks.T050.block_transport"
  ],
  "diagnostics.Fixed52ExchangeChunks.Pilot": [
    "FCP.BFSSFixed52ExchangeChunks.Pilot.exchange_pair_all_coordinates",
    "FCP.BFSSFixed52ExchangeChunks.Pilot.exchange_single_all_coordinates",
    "FCP.BFSSFixed52ExchangeChunks.Pilot.exchange_missing_partner_control"
  ]
}
GEN = "research/computational/python-first-20261124/bfss-physical-implication/local-exact/generate_fixed52_exchange_shards.mjs"
COUNTS = [(61,151),(65,161),(65,161),(65,161),(63,156),(65,161),(65,161),(65,161)]
SENTINEL = "BFSS_FIXED52_BA_EXCHANGE_SHARD_STRICT_GREEN"
ROOT = "diagnostics.Fixed52ExchangeChunks."
NS = "FCP.BFSSFixed52ExchangeChunks."


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check_roots(p, expected):
    s=p.read_text()
    assert not any(b in s for b in ("error:","error(lean.","sorryAx","unsolved goals","unknown identifier")),p
    reports=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    assert [n for n,_ in reports]==expected,(p,reports,expected)
    for n,ax in reports:
        assert {a.strip() for a in ax.split(",") if a.strip()}<={"propext","Classical.choice","Quot.sound"},(n,ax)


def run(cmd, log, cwd=None):
    print("BA RUN", " ".join(cmd),flush=True)
    with log.open("w") as f:
        proc=subprocess.Popen(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        for line in proc.stdout:
            print(line,end="",flush=True)
            f.write(line)
            f.flush()
        code=proc.wait()
    assert code==0,(log,code)


def manifest(e, shard):
    m=json.loads((e/"generated/manifest.json").read_text())
    assert m["shard"]==shard and m["records"]==(2398 if shard<4 else 2386)
    groups=m["groups"]
    blocks=m["blocks"]
    assert len(groups)==18 and sum(len(g)==1 for g in groups)==4
    assert len(blocks)==len(set(blocks))==32 and blocks==[b for g in groups for b in g]
    assert all(0<=b<256 for b in blocks)
    def dest(b):
        x=b<<16
        q=0
        for j in range(8):
            a=(x>>(3*j))&7
            q|=((a&1)|((a&2)<<1)|((a&4)>>1))<<(3*j)
        return q>>16
    assert all(g==([g[0]] if dest(g[0])==g[0] else [g[0],dest(g[0])]) and g==sorted(g) for g in groups)
    names=[f"{ROOT}{kind}{b:03d}" for kind in ("B","T") for b in sorted(blocks)]+[ROOT+f"Shard{shard}"]
    assert [f["module"] for f in m["modules"]]==names
    for f in m["modules"]:
        mod=f["module"]
        name=mod.rsplit(".",1)[1]
        p=Path(f["path"])
        assert p==Path("lean")/(mod.replace(".","/")+".lean")
        src=e/"generated"/p
        assert digest(src)==f["sha256"]
        s=src.read_text()
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
        expected=["source_eq","map_eq","source_bounded"] if name.startswith("B") else ["mapped_perm","block_transport"] if name.startswith("T") else ["shard_exchange"]
        assert f["roots"]==[NS+name+"."+r for r in expected]
        assert re.findall(r"(?m)^#print axioms (\S+)$",s)==expected
        assert f["reused"]==(mod in BASE_EXPECTED)
        if f["reused"]:
            assert p.read_bytes()==src.read_bytes() and f["roots"]==BASE_EXPECTED[mod]
        else:
            assert p.is_file() and digest(p)==f["sha256"]
    new=[f for f in m["modules"] if not f["reused"]]
    assert (len(new),sum(len(f["roots"]) for f in new))==COUNTS[shard]
    return m,new


def prepare(e,shard):
    a=e/"generated"
    b=e/"generated-repeat"
    for p in (a,b):
        run(["node",GEN,str(shard),str(p)],e/(p.name+".log"))
    def hashes(p):
        return {str(x.relative_to(p)):digest(x) for x in p.rglob("*") if x.is_file()}
    assert hashes(a)==hashes(b)
    shutil.rmtree(b)
    m=json.loads((a/"manifest.json").read_text())
    for f in m["modules"]:
        p=Path(f["path"])
        assert p.parent==Path("lean/diagnostics/Fixed52ExchangeChunks")
        if f["reused"]:
            assert p.read_bytes()==(a/p).read_bytes()
        else:
            assert not p.exists()
            shutil.copyfile(a/p,p)
    manifest(e,shard)
    print("BA DETERMINISTIC GENERATED SOURCE GREEN",shard,flush=True)


def check_prefix(e,mods):
    expected=[m+" exit=0" for m in mods]
    for phase in ("compile","replay"):
        assert (e/(phase+"-status.txt")).read_text().splitlines()==expected


def compile_stage(e,shard,stage):
    m,new=manifest(e,shard)
    start=16*stage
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


def qualify(e,shard):
    m,new=manifest(e,shard)
    expected={**BASE_EXPECTED,**{f["module"]:f["roots"] for f in new}}
    check_prefix(e,list(expected))
    lines=(e/"compiled-sha256.txt").read_text().splitlines()
    seen=set()
    for line in lines:
        h,p=line.split()
        assert p not in seen and re.fullmatch(r"[0-9a-f]{64}",h)
        seen.add(p)
        assert digest(Path("lean")/p)==h==digest(e/"compiled"/p)
    required={".lake/build/lib/lean/"+mod.replace(".","/")+".olean" for mod in expected}
    assert required<=seen<=required|{p+s for p in required for s in (".private",".server")}
    for mod,roots in expected.items():
        check_roots(e/(mod+".compile.log"),roots)
        assert "replaying "+mod in (e/(mod+".replay.log")).read_text()
        assert re.fullmatch(r"wall_seconds=[0-9.]+ max_rss_kib=\d+ exit=0",(e/(mod+"-time.txt")).read_text().strip())
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    receipt={k:m[k] for k in ("shard","groups","blocks","records")}
    receipt.update(candidate=os.environ["GITHUB_SHA"],d2Run=49462303135,d2Artifact=16845525366,
                   manifestSha256=digest(e/"generated/manifest.json"),compiledSha256=digest(e/"compiled-sha256.txt"),
                   newModules=len(new),newRoots=COUNTS[shard][1],totalModules=len(expected),totalRoots=sum(map(len,expected.values())))
    (e/"ba-shard-summary.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(SENTINEL,flush=True)


if __name__=="__main__":
    op=sys.argv[1]
    e=Path(sys.argv[2]).resolve()
    shard=int(sys.argv[3])
    assert 0<=shard<8
    if op=="prepare":
        prepare(e,shard)
    elif op=="compile":
        stage=int(sys.argv[4])
        assert 0<=stage<5
        compile_stage(e,shard,stage)
    elif op=="qualify":
        qualify(e,shard)
    else:
        raise ValueError(op)
