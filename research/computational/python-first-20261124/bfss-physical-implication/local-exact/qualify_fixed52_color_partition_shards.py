"""Replay the AV R4 proof recipe in eight disjoint, balanced source-partition shards."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from generate_fixed52_color_partition_pilot import generate
from qualify_fixed52_color_template_library import inventory, run, check_roots, compiled_path, digest

SHARDS = [
    [36,44,132,108,4,160,12,128,0],
    [38,46,134,110,6,162,14,130,2],
    [52,48,148,112,20,188,16,156,28],
    [54,50,150,114,22,190,18,158,30],
    [164,100,172,140,32,228,96,236,224],
    [166,102,174,142,34,230,98,238,226],
    [180,116,176,144,60,244,124,240,252],
    [182,118,178,146,62,246,126,242,254],
]
SEED = Path("lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52SeedData.lean")
SEED_BLOB = "ea83d318f36e1a2f169169dffc7b5a6efcebda46"
DIR = Path("lean/diagnostics/Fixed52ColorPartitionFull")
PREFIX = "diagnostics.Fixed52ColorPartitionFull."
NS = "FCP.BFSSFixed52ColorPartitionFull."
OLD_PREFIX = "diagnostics.Fixed52ColorPartitionPilot."
OLD_NS = "FCP.BFSSFixed52ColorPartitionPilot"
SENTINEL = "BFSS_FIXED52_AW_PARTITION_SHARD_STRICT_GREEN"


def independent_inventory():
    data = SEED.read_bytes()
    assert hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == SEED_BLOB
    raw = re.findall(r'"([0-9a-f]+)"', data.decode())
    assert len(raw) == 256
    def owner(b):
        # Clear the active low bit; canonicalize the two high-bit pairs.
        b = b & ~1
        for j in (2, 5):
            if (b >> j) & 3 == 2:
                b ^= 3 << j
        return b
    groups = {g: dict(group=g, blocks=[], sectors=0, coordinates=0, records=0)
              for g in sorted({owner(b) for b in range(256)})}
    keys = {}
    for b, block in enumerate(raw):
        assert block and len(block) % 6 == 0
        g = owner(b)
        groups[g]["blocks"].append(b)
        groups[g]["records"] += len(block)//6
        prev = -1
        for i in range(0, len(block), 6):
            n, v = int(block[i:i+4], 16), int(block[i+4:i+6], 16)-128
            assert n > prev and v
            prev = n
            m = b*65536 + n
            k, key = 0, m
            for j in range(8):
                if (m >> (3*j)) & 3 in (1, 2):
                    k += 1
                    key = (key & ~(3 << (3*j))) | (1 << (3*j))
            assert owner(key//65536) == g
            keys[key] = (g, 2**k)
    widths = {g: [] for g in groups}
    for key, (g, coords) in sorted(keys.items()):
        groups[g]["sectors"] += 1
        groups[g]["coordinates"] += coords
        widths[g].append(coords)
    chunks = {}
    for g, ws in widths.items():
        cs = []
        for w in ws:
            if not cs or len(cs[-1]) >= 16 or sum(cs[-1])+w > 256:
                cs.append([])
            cs[-1].append(w)
        chunks[g] = [(len(c), sum(c)) for c in cs]
    assert len(groups) == 72 and len(keys) == 2392
    assert sorted(g for gs in SHARDS for g in gs) == list(groups)
    assert sorted(b for gs in SHARDS for g in gs for b in groups[g]["blocks"]) == list(range(256))
    for gs in SHARDS:
        assert len(gs) == 9
        assert sum(len(groups[g]["blocks"]) for g in gs) == 32
        assert tuple(sum(groups[g][k] for g in gs) for k in ("sectors","coordinates","records")) == (299,4982,2392)
    return groups, chunks


def checked_manifest(e, g, groups, chunks):
    tag = f"G{g:03d}"
    d = json.loads((e/"raw"/tag/"manifest.json").read_text())
    assert d["seedBlob"] == SEED_BLOB
    assert d["partition"] == list(groups.values())
    group = groups[g]
    assert (d["group"], d["blocks"], d["sectors"], d["coordinates"], d["emittedRecords"]) == (
        g, group["blocks"], group["sectors"], group["coordinates"], group["records"])
    assert [(c["sectors"], c["coordinates"]) for c in d["chunks"]] == chunks[g]
    assert sum(c["records"] for c in d["chunks"]) == group["records"]
    assert 0 < d["templates"] <= 171
    ns = OLD_NS + "."
    names = [f"Chunk{i:03d}" for i in range(len(chunks[g]))] + ["GroupData"]
    names += [f"Block{b:03d}" for b in group["blocks"]] + ["Assembly"]
    roots = [[ns+f"chunk_{i:03d}_{s}" for s in ("emitted","bound","zero")]
             for i in range(len(chunks[g]))]
    roots += [[ns+"group_records_bound",ns+"group_records_zero"]]
    roots += [[ns+f"block{b:03d}_checked",ns+f"block{b:03d}_perm"] for b in group["blocks"]]
    roots += [[ns+s for s in ("pilot_group_source","pilot_group_zero","pilot_outside_control")]]
    assert [m["module"] for m in d["modules"]] == [OLD_PREFIX+n for n in names]
    assert [m["file"] for m in d["modules"]] == [n+".lean" for n in names]
    assert [m["roots"] for m in d["modules"]] == roots
    assert {p.name for p in (e/"raw"/tag).iterdir()} == {"manifest.json",*(n+".lean" for n in names)}
    return d


def transformed(e, g, item, groups):
    tag = f"G{g:03d}"
    s = (e/"raw"/tag/item["file"]).read_text()
    s = s.replace(OLD_PREFIX, PREFIX+tag+".").replace(OLD_NS, NS+tag)
    # R1 RED: the AV pilot always used multiple chunks, but eight AW
    # groups contain exactly one. Their append/and lemmas are unused.
    manifest = json.loads((e/"raw"/tag/"manifest.json").read_text())
    if len(manifest["chunks"]) == 1:
        if item["file"] == "GroupData.lean":
            old = ("simp only [groupRecords, groupBlocks, colorRecordsInBlocks_append,\n"
                   "    chunk_000_bound, Bool.and_self]")
            assert s.count(old) == 1
            s = s.replace(old, "simp only [groupRecords, groupBlocks, chunk_000_bound]")
        elif re.fullmatch(r"Block\d{3}\.lean", item["file"]):
            old = "simp only [groupRecords, colorBlockSlice_append, "
            assert s.count(old) == 1
            s = s.replace(old, "simp only [groupRecords, ")
    if item["file"] == "Assembly.lean":
        # The AV control (mask 1) is inside class 0. Use a real outside block.
        outside = next(b for b in range(256) if b not in groups[g]["blocks"])
        old = "colorRecordsInBlocks groupBlocks [(1, 1)] = false"
        assert s.count(old) == 1
        s = s.replace(old, f"colorRecordsInBlocks groupBlocks [({65536*outside+1}, 1)] = false")
    roots = [r.replace(OLD_NS, NS+tag) for r in item["roots"]]
    module = item["module"].replace(OLD_PREFIX, PREFIX+tag+".")
    assert OLD_NS not in s and OLD_PREFIX not in s
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert [NS+tag+"."+r for r in re.findall(r"(?m)^#print axioms (\S+)$",s)] == roots
    return s, dict(module=module, roots=roots)


def prepare(e, shard):
    groups, chunks = independent_inventory()
    assert not DIR.exists()
    for g in SHARDS[shard]:
        tag = f"G{g:03d}"
        generate(SEED, e/"generated"/"manifest.json", e/"raw"/tag, g)
        generate(SEED, e/"generated-repeat"/"manifest.json", e/"repeat"/tag, g)
        a,b = e/"raw"/tag, e/"repeat"/tag
        assert sorted(x.name for x in a.iterdir()) == sorted(x.name for x in b.iterdir())
        for f in a.iterdir():
            assert f.read_bytes() == (b/f.name).read_bytes()
        d = checked_manifest(e,g,groups,chunks)
        for item in d["modules"]:
            s,_ = transformed(e,g,item,groups)
            f = DIR/tag/item["file"]
            f.parent.mkdir(parents=True,exist_ok=True)
            f.write_text(s)
            dest = e/"group-sources"/tag/item["file"]
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_text(s)
    modules(e, shard)
    print("BFSS_FIXED52_AW_SHARD_GENERATION_READY",shard,flush=True)


def modules(e, shard):
    groups,chunks = independent_inventory()
    ao = inventory(e)
    required = set()
    allmods = []
    expected_files = set()
    for g in SHARDS[shard]:
        tag = f"G{g:03d}"
        d = checked_manifest(e,g,groups,chunks)
        required.update(d["batches"])
        for item in d["modules"]:
            s,m = transformed(e,g,item,groups)
            f = DIR/tag/item["file"]
            assert f.read_text() == s == (e/"group-sources"/tag/item["file"]).read_text()
            expected_files.add(f)
            allmods.append(m)
    assert set(DIR.rglob("*.lean")) == expected_files
    chosen = [m for m in ao if m["module"] in required or m["module"] == "diagnostics.Fixed52ColorTemplates.Basis"]
    assert set(m["module"] for m in chosen) == required | {"diagnostics.Fixed52ColorTemplates.Basis"}
    selected = chosen + allmods
    assert len(set(m["module"] for m in selected)) == len(selected)
    assert len({r for m in selected for r in m["roots"]}) == sum(len(m["roots"]) for m in selected)
    return selected


def main():
    phase,e,shard = sys.argv[1],Path(sys.argv[2]).resolve(),int(sys.argv[3])
    assert 0 <= shard < len(SHARDS)
    if phase == "prepare":
        prepare(e,shard)
        return
    selected=modules(e,shard)
    expected=[m["module"]+" exit=0" for m in selected]
    status=e/"generated-compile-status.txt"
    manifest=e/"generated-compiled-manifest.json"
    replay=e/"generated-replay-status.txt"
    if phase == "compile":
        receipts={}
        for item in selected:
            mod=item["module"]
            rel=mod.replace(".","/")+".lean"
            out=compiled_path(mod)
            assert not out.exists(),out
            out.parent.mkdir(parents=True,exist_ok=True)
            log=e/(mod+".compile.log")
            timing=e/(mod+".compile-time.txt")
            run(["/usr/bin/time","-f","wall_seconds=%e max_rss_kib=%M exit=%x",
                 "-o",str(timing),"timeout","--kill-after=10s","150s","stdbuf","-oL","-eL",
                 "lake","env","lean","-R",".","-DElab.async=false","-DautoImplicit=false",
                 "-DwarningAsError=true","-o",str(out.relative_to("lean")),rel],log)
            check_roots(log,item["roots"])
            assert out.stat().st_size>0
            assert re.fullmatch(r"wall_seconds=[0-9.]+ max_rss_kib=\d+ exit=0",timing.read_text().strip())
            receipts[mod]={}
            for suffix in ("",".server",".private"):
                f=Path(str(out)+suffix)
                if f.exists():
                    receipts[mod][str(f)]=digest(f)
                    dest=e/"compiled"/f.relative_to("lean")
                    dest.parent.mkdir(parents=True,exist_ok=True)
                    shutil.copyfile(f,dest)
            with status.open("a") as f:
                f.write(mod+" exit=0\n")
            manifest.write_text(json.dumps(receipts,indent=2)+"\n")
            print("AW COMPILE PASS",mod,timing.read_text().strip(),flush=True)
        assert status.read_text().splitlines()==expected
    elif phase=="replay":
        receipts=json.loads(manifest.read_text())
        assert list(receipts)==[m["module"] for m in selected]
        assert status.read_text().splitlines()==expected
        for item in selected:
            mod=item["module"]
            check_roots(e/(mod+".compile.log"),item["roots"])
            assert str(compiled_path(mod)) in receipts[mod]
            for file,h in receipts[mod].items():
                assert digest(Path(file))==digest(e/"compiled"/Path(file).relative_to("lean"))==h
            run(["timeout","--kill-after=10s","150s","lake","env","leanchecker","-v",mod],
                e/(mod+".replay.log"))
            for file,h in receipts[mod].items():
                assert digest(Path(file))==h
            with replay.open("a") as f:
                f.write(mod+" exit=0\n")
        assert replay.read_text().splitlines()==expected
        assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==os.environ["GITHUB_SHA"]
        subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
        modules(e,shard)
        summary=dict(shard=shard,groups=SHARDS[shard],blocks=32,sectors=299,coordinates=4982,records=2392,
                     modules=len(selected),roots=sum(len(m["roots"]) for m in selected),
                     seedBlob=SEED_BLOB,candidate=os.environ["GITHUB_SHA"])
        (e/"shard-summary.json").write_text(json.dumps(summary,indent=2)+"\n")
        print(SENTINEL,flush=True)
    else:
        raise ValueError(phase)


if __name__ == "__main__":
    main()
