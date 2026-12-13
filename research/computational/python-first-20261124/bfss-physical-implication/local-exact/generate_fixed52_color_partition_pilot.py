"""Generate a bounded class of the plane-01 source partition; Lean checks every emitted equality."""
import hashlib
import json
import math
from pathlib import Path
import re
import sys

from generate_fixed52_block_checks import block_lines

SEED_BLOB = "ea83d318f36e1a2f169169dffc7b5a6efcebda46"
PREFIX = "diagnostics.Fixed52ColorPartitionPilot."
NS = "FCP.BFSSFixed52ColorPartitionPilot."
NATIVE = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorGroupBinding"


def owner(b):
    g = b & ~1
    for j in (2,5):
        if (g >> j) & 3 == 2:
            g ^= 3 << j
    return g


def generate(seed_path, catalog_path, out, group=36):
    data = seed_path.read_bytes()
    assert hashlib.sha1(f"blob {len(data)}\0".encode()+data).hexdigest() == SEED_BLOB
    raw = re.findall(r'"([0-9a-f]+)"',data.decode())
    assert len(raw)==256
    seed={}
    for b,block in enumerate(raw):
        assert len(block)%6==0
        prev=-1
        for i in range(0,len(block),6):
            w=block[i:i+6]
            n,v=int(w[:4],16),int(w[4:],16)-128
            assert n>prev and v
            seed[65536*b+n]=v
            prev=n
    assert len(seed)==19136 and sum(v*v for v in seed.values())==8072064
    d=json.loads(catalog_path.read_text())
    assert d["seedBlob"]==SEED_BLOB and d["templates"]==171
    ids={(t["k"],tuple(t["v"])):t["id"] for t in d["entries"]}
    assert len(ids)==171
    batch={}
    for mod in d["modules"]:
        for root in mod["roots"]:
            m=re.fullmatch(r"FCP.BFSSFixed52ColorTemplates.template_(\d{3})_zero",root)
            if m:
                batch[int(m[1])]=mod["module"]
    assert set(batch)==set(range(171))
    sectors={}
    for m,v in seed.items():
        key,u,sites=m,0,[]
        for j in range(8):
            pair=(m>>(3*j))&3
            if pair in (1,2):
                u|=(pair==2)<<len(sites)
                sites.append(j)
                key=(key&~(3<<(3*j)))|(1<<(3*j))
        if key not in sectors:
            sectors[key]=(sites,{})
        active,entries=sectors[key]
        assert active==sites and u not in entries
        entries[u]=(m,v)
    assert len(sectors)==2392
    classes={g:[b for b in range(256) if owner(b)==g] for g in sorted({owner(b) for b in range(256)})}
    assert len(classes)==72 and sorted(b for bs in classes.values() for b in bs)==list(range(256))
    inventory={g:[] for g in classes}
    for key,(sites,entries) in sorted(sectors.items()):
        k=len(sites)
        values=[entries.get(u,(0,0))[1] for u in range(2**k)]
        scale=math.gcd(*values)*(1 if next(v for v in values if v)>0 else -1)
        tid=ids[k,tuple(v//scale for v in values)]
        expected=[]
        g=owner(key//65536)
        for u,v in enumerate(values):
            m=key
            for i,j in enumerate(sites):
                if u>>i&1:
                    m^=3<<(3*j)
            assert owner(m//65536)==g
            assert (not v and u not in entries) or entries[u]==(m,v)
            if v:
                expected.append((m,v))
        inventory[g].append(dict(key=key,sites=sites,tid=tid,scale=scale,
                                  coords=len(values),records=expected))
    assert sum(s["coords"] for ss in inventory.values() for s in ss)==39856
    assert sorted(r for ss in inventory.values() for s in ss for r in s["records"])==sorted(seed.items())
    bs=classes[group]
    selected=inventory[group]
    chunks=[]
    for s in selected:
        if not chunks or len(chunks[-1])>=16 or sum(x["coords"] for x in chunks[-1])+s["coords"]>256:
            chunks.append([])
        chunks[-1].append(s)
    required=sorted({batch[s["tid"]] for s in selected})
    out.mkdir(parents=True,exist_ok=False)
    modules=[]
    header="""set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ColorPartitionPilot
open FCP.BFSSFixed52 FCP.BFSSFixed52ColorTemplates FCP.BFSSMSYPackedColor OAI.BFSSQuantum

"""
    def add(name,imports,body,roots):
        text="".join(f"import {m}\n" for m in imports)+"\n"+header+body+"\nend FCP.BFSSFixed52ColorPartitionPilot\n"
        (out/(name+".lean")).write_text(text)
        modules.append(dict(module=PREFIX+name,file=name+".lean",roots=[NS+r for r in roots]))
    def literal(rs):
        return "["+", ".join(f"({m}, {v})" for m,v in rs)+"]"
    def append_expr(names):
        expr=names[0]
        for n in names[1:]:
            expr=f"({expr} ++ {n})"
        return expr
    bl="["+", ".join(map(str,bs))+"]"
    names=[]
    chunk_records=[]
    for c,chunk in enumerate(chunks):
        name=f"chunk_{c:03d}"
        names.append(name)
        body,certs,expected=[],[],[]
        for i,s in enumerate(chunk):
            tag=f"{c:03d}_{i:02d}"
            layout="layout_"+tag
            cert="cert_"+tag
            sites=s["sites"]
            k=len(sites)
            inv=["some "+str(sites.index(j)) if j in sites else "none" for j in range(8)]
            body.append(f"""def {layout} : Plane01Layout {k} where
  representative := {s["key"]}
  site := fun i => ([{", ".join(map(str,sites))}] : List (Fin 8))[i.val]?.getD 0
  index := fun j => ([{", ".join(inv)}] : List (Option (Fin {k})))[j.val]?.getD none
  index_site := by decide +kernel
  site_index := by decide +kernel
  inactive_equal := by decide +kernel
  active_ne := by decide +kernel
  ordered := by
    unfold StrictMono
    decide +kernel

def {cert} : Plane01Certificate where
  width := {k}
  layout := {layout}
  scale := {s["scale"]}
  vector := template_{s["tid"]:03d}
  zero := template_{s["tid"]:03d}_zero

""")
            certs.append(cert)
            expected.extend(s["records"])
        chunk_records.append(expected)
        body.append(f"""def {name} : List Plane01Certificate := [{", ".join(certs)}]

def {name}_records : List (ℕ × ℤ) := {literal(expected)}

theorem {name}_emitted : (plane01RecordLists {name}).flatten = {name}_records := by
  decide +kernel

#print axioms {name}_emitted

theorem {name}_bound : colorRecordsInBlocks {bl} {name}_records = true := by
  decide +kernel

#print axioms {name}_bound

section
attribute [local irreducible] {name} {name}_records

theorem {name}_zero (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val {name}_records) 0 1 m = 0 := by
  have h := plane01RecordLists_residual_zero {name} m
  rw [{name}_emitted] at h
  exact h

#print axioms {name}_zero
end
""")
        add(f"Chunk{c:03d}",[NATIVE]+sorted({batch[s["tid"]] for s in chunk}),
            "".join(body),[name+"_emitted",name+"_bound",name+"_zero"])
    recs=[n+"_records" for n in names]
    # Left association agrees with ordinary ++ notation.
    proof=names[0]+"_zero"
    for n in names[1:]:
        proof=f"(plane01_records_append_zero {proof} {n}_zero)"
    body=f"""def groupBlocks : List (Fin 256) := {bl}

def groupRecords : List (ℕ × ℤ) := {append_expr(recs)}

section
attribute [local irreducible] {" ".join(recs)}

theorem group_records_bound : colorRecordsInBlocks groupBlocks groupRecords = true := by
  simp only [groupRecords, groupBlocks, colorRecordsInBlocks_append,
    {", ".join(n+"_bound" for n in names)}, Bool.and_self]

#print axioms group_records_bound

theorem group_records_zero (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val groupRecords) 0 1 m = 0 :=
  {proof} m

#print axioms group_records_zero
end
"""
    add("GroupData",[PREFIX+f"Chunk{i:03d}" for i in range(len(chunks))],body,
        ["group_records_bound","group_records_zero"])
    for b in bs:
        tag=f"b{b:03d}"
        body=["""private theorem checked_of_text (b : ℕ) (s : String)
    (he : (seedBlocks[b]?.getD "") = s)
    (hc : checkBlockFrom 0 s.toList = true) : blockCheck b = true := by
  unfold blockCheck
  rw [he]
  exact hc

""","\n".join(block_lines(b,raw[b]))+"\n"]
        slice_names=[]
        for n,rs in zip(names,chunk_records):
            sn=f"{tag}_{n}_slice"
            slice_names.append(sn)
            expected=[r for r in rs if r[0]//65536==b]
            body.append(f"""private def {sn} : List (ℕ × ℤ) := {literal(expected)}

private theorem {sn}_eq : colorBlockSlice {b} {n}_records = {sn} := by
  decide +kernel

""")
        source=[(m,v) for m,v in seed.items() if m//65536==b]
        append=append_expr(slice_names)
        body.append(f"""private def {tag}_source : List (ℕ × ℤ) := {literal(source)}

private theorem {tag}_source_eq : colorSourceBlock {b} = {tag}_source := by
  decide +kernel

private theorem {tag}_literal_sorted :
    SparseAccumulator.radixRecords 24 ({append}) =
      SparseAccumulator.radixRecords 24 {tag}_source := by
  decide +kernel

section
attribute [local irreducible] {" ".join(recs)} {" ".join(slice_names)} {tag}_source

theorem block{b:03d}_perm : (colorBlockSlice {b} groupRecords).Perm (colorSourceBlock {b}) := by
  have h : colorBlockSlice {b} groupRecords = {append} := by
    simp only [groupRecords, colorBlockSlice_append, {", ".join(sn+"_eq" for sn in slice_names)}]
  have hs : SparseAccumulator.radixRecords 24 (colorBlockSlice {b} groupRecords) =
      SparseAccumulator.radixRecords 24 (colorSourceBlock {b}) := by
    calc
      _ = SparseAccumulator.radixRecords 24 ({append}) :=
        congrArg (SparseAccumulator.radixRecords 24) h
      _ = SparseAccumulator.radixRecords 24 {tag}_source := {tag}_literal_sorted
      _ = _ := congrArg (SparseAccumulator.radixRecords 24) {tag}_source_eq.symm
  have hl := SparseAccumulator.radixRecords_perm 24 (colorBlockSlice {b} groupRecords)
  have hr := SparseAccumulator.radixRecords_perm 24 (colorSourceBlock {b})
  rw [hs] at hl
  exact hl.symm.trans hr

#print axioms block{b:03d}_perm
end
""")
        add(f"Block{b:03d}",[PREFIX+"GroupData"],"".join(body),[f"block{b:03d}_checked",f"block{b:03d}_perm"])
    cases=" | ".join("rfl" for _ in bs)
    checks="\n".join(f"  · exact block{b:03d}_checked" for b in bs)
    perms="\n".join(f"  · exact block{b:03d}_perm" for b in bs)
    body=f"""private theorem group_nodup : groupBlocks.Nodup := by decide +kernel

private theorem group_checked (b : Fin 256) (hb : b ∈ groupBlocks) :
    blockCheck b.val = true := by
  simp only [groupBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with {cases}
{checks}

private theorem group_perms (b : Fin 256) (hb : b ∈ groupBlocks) :
    (colorBlockSlice b groupRecords).Perm (colorSourceBlock b) := by
  simp only [groupBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with {cases}
{perms}

section
attribute [local irreducible] groupRecords

def qualifiedGroup : Plane01SourceGroup where
  blocks := groupBlocks
  records := groupRecords
  zero := group_records_zero
  source := colorGroup_source_eq groupBlocks groupRecords group_nodup group_checked
    group_records_bound group_perms

theorem pilot_group_source (m : Occupation) :
    recordSum m.val qualifiedGroup.records =
      recordSum m.val (qualifiedGroup.blocks.flatMap colorSourceBlock) :=
  qualifiedGroup.source m

#print axioms pilot_group_source

theorem pilot_group_zero (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val qualifiedGroup.records) 0 1 m = 0 :=
  qualifiedGroup.zero m

#print axioms pilot_group_zero
end

theorem pilot_outside_control :
    colorRecordsInBlocks groupBlocks [(1, 1)] = false := by decide +kernel

#print axioms pilot_outside_control
"""
    add("Assembly",[PREFIX+f"Block{b:03d}" for b in bs],body,
        ["pilot_group_source","pilot_group_zero","pilot_outside_control"])
    manifest=dict(seedBlob=SEED_BLOB,group=group,blocks=bs,sectors=len(selected),
                  coordinates=sum(s["coords"] for s in selected),
                  emittedRecords=sum(len(s["records"]) for s in selected),
                  templates=len({s["tid"] for s in selected}),batches=required,
                  chunks=[dict(sectors=len(c),coordinates=sum(s["coords"] for s in c),
                               records=sum(len(s["records"]) for s in c)) for c in chunks],
                  partition=[dict(group=g,blocks=classes[g],sectors=len(ss),
                      coordinates=sum(s["coords"] for s in ss),
                      records=sum(len(s["records"]) for s in ss)) for g,ss in inventory.items()],
                  modules=modules)
    (out/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    print(json.dumps({k:v for k,v in manifest.items() if k!="partition"},indent=2))


if __name__=="__main__":
    generate(*map(Path,sys.argv[1:4]),int(sys.argv[4]) if len(sys.argv)>4 else 36)
