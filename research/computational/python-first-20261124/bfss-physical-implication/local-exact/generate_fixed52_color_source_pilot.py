"""Generate the bounded AU block-41 pilot from the frozen seed and AO manifest."""
import hashlib
import json
import math
from pathlib import Path
import re
import sys

SEED_BLOB = "ea83d318f36e1a2f169169dffc7b5a6efcebda46"
PREFIX = "diagnostics.Fixed52ColorSourcePilot."
NS = "FCP.BFSSFixed52ColorSourcePilot."
NATIVE = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSourceBinding"
AO = "diagnostics.Fixed52ColorTemplates."


def generate(seed_path, catalog_path, out):
    data = seed_path.read_bytes()
    assert hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == SEED_BLOB
    blocks = re.findall(rb'"([0-9a-f]+)"', data)
    assert len(blocks) == 256
    seed = {}
    for b, block in enumerate(blocks):
        assert len(block) % 6 == 0
        prev = -1
        for i in range(0, len(block), 6):
            w = block[i:i+6]
            n, v = int(w[:4], 16), int(w[4:], 16)-128
            assert n > prev and v
            seed[65536*b+n] = v
            prev = n
    assert len(seed) == 19136 and sum(v*v for v in seed.values()) == 8072064
    d = json.loads(catalog_path.read_text())
    assert d["seedBlob"] == SEED_BLOB and d["templates"] == 171
    ids = {(t["k"], tuple(t["v"])): t["id"] for t in d["entries"]}
    assert len(ids) == 171
    batch = {}
    for mod in d["modules"]:
        for root in mod["roots"]:
            m = re.fullmatch(r"FCP.BFSSFixed52ColorTemplates.template_(\d{3})_zero", root)
            if m:
                batch[int(m[1])] = mod["module"]
    assert set(batch) == set(range(171))
    groups = {}
    for m, v in seed.items():
        key, u, sites = m, 0, []
        for j in range(8):
            pair = (m >> (3*j)) & 3
            if pair in (1, 2):
                u |= (pair == 2) << len(sites)
                sites.append(j)
                key = (key & ~(3 << (3*j))) | (1 << (3*j))
        if key not in groups:
            groups[key] = (sites, {})
        active, entries = groups[key]
        assert sites == active and u not in entries
        entries[u] = (m, v)
    assert len(groups) == 2392
    selected = []
    for key, (sites, entries) in sorted(groups.items()):
        if not any(m//65536 == 41 for m, _ in entries.values()):
            continue
        k = len(sites)
        values = [entries.get(u, (0,0))[1] for u in range(2**k)]
        scale = math.gcd(*values) * (1 if next(v for v in values if v) > 0 else -1)
        tid = ids[k, tuple(v//scale for v in values)]
        expected = []
        for u, v in enumerate(values):
            m = key
            for i, j in enumerate(sites):
                if u >> i & 1:
                    m ^= 3 << (3*j)
            assert (not v and u not in entries) or entries[u] == (m, v)
            if v and m//65536 == 41:
                expected.append((m,v))
        selected.append(dict(key=key, sites=sites, tid=tid, scale=scale,
                             coords=len(values), records=len(entries), expected=expected))
    assert len(selected) == 38 and sum(s["coords"] for s in selected) == 1616
    assert sum(s["records"] for s in selected) == 764
    source = [(m,v) for m,v in seed.items() if m//65536 == 41]
    assert len(source) == 130
    assert sorted(r for s in selected for r in s["expected"]) == sorted(source)
    chunks = []
    for s in selected:
        if not chunks or len(chunks[-1]) >= 8 or sum(x["coords"] for x in chunks[-1])+s["coords"] > 256:
            chunks.append([])
        chunks[-1].append(s)
    assert len(chunks) == 8
    required = sorted({batch[s["tid"]] for s in selected})
    assert len(required) == 18 and len({s["tid"] for s in selected}) == 33
    out.mkdir(parents=True, exist_ok=True)
    modules = []
    header = """set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ColorSourcePilot
open FCP.BFSSFixed52 FCP.BFSSFixed52ColorTemplates FCP.BFSSMSYPackedColor OAI.BFSSQuantum

"""
    def add(name, imports, body, roots):
        text = "".join(f"import {m}\n" for m in imports)+"\n"+header+body+"\nend FCP.BFSSFixed52ColorSourcePilot\n"
        (out/(name+".lean")).write_text(text)
        modules.append(dict(module=PREFIX+name, file=name+".lean", roots=[NS+r for r in roots]))
    def literal(rs):
        return "["+", ".join(f"({m}, {v})" for m,v in rs)+"]"
    for c, chunk in enumerate(chunks):
        name = f"chunk_{c:03d}"
        body, certs, expected = [], [], []
        for i,s in enumerate(chunk):
            tag = f"{c:03d}_{i:02d}"
            layout = "layout_"+tag
            cert = "cert_"+tag
            sites = s["sites"]
            k = len(sites)
            inv = ["some "+str(sites.index(j)) if j in sites else "none" for j in range(8)]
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
            expected.extend(s["expected"])
        body.append(f"""def {name} : List Plane01Certificate := [{", ".join(certs)}]

def {name}_expected : List (ℕ × ℤ) := {literal(expected)}

theorem {name}_block : plane01BlockRecords 41 {name} = {name}_expected := by
  decide +kernel

#print axioms {name}_block
""")
        add(f"Chunk{c:03d}", [NATIVE]+sorted({batch[s["tid"]] for s in chunk}),
            "".join(body), [name+"_block"])
    names = [f"chunk_{i:03d}" for i in range(len(chunks))]
    expected = " ++ ".join(n+"_expected" for n in names)
    body = f"""def pilot : List Plane01Certificate := {" ++ ".join(names)}

theorem pilot_block41_sorted_eq :
    SparseAccumulator.radixRecords 24 (plane01BlockRecords 41 pilot) =
      SparseAccumulator.radixRecords 24 (colorSourceBlock 41) := by
  have h : plane01BlockRecords 41 pilot = {expected} := by
    simp only [pilot, plane01BlockRecords_append, {", ".join(n+"_block" for n in names)}]
  calc
    _ = SparseAccumulator.radixRecords 24 ({expected}) :=
      congrArg (SparseAccumulator.radixRecords 24) h
    _ = _ := by decide +kernel

#print axioms pilot_block41_sorted_eq

theorem pilot_block41_perm :
    (plane01BlockRecords 41 pilot).Perm (colorSourceBlock 41) :=
  plane01Block_sorted_perm 41 pilot pilot_block41_sorted_eq

#print axioms pilot_block41_perm

theorem pilot_block41_coefficient (m : Occupation) (hb : m.val / 65536 = 41) :
    recordSum m.val (plane01RecordLists pilot).flatten = seedCoefficient m.val :=
  plane01Block_source_coefficient 41 pilot m hb fixedSeed_block41_check pilot_block41_perm

#print axioms pilot_block41_coefficient

theorem pilot_global_residual (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val (plane01RecordLists pilot).flatten) 0 1 m = 0 :=
  plane01RecordLists_residual_zero pilot m

#print axioms pilot_global_residual
"""
    add("Assembly", [PREFIX+f"Chunk{i:03d}" for i in range(len(chunks))], body,
        ["pilot_block41_sorted_eq","pilot_block41_perm","pilot_block41_coefficient","pilot_global_residual"])
    manifest = dict(seedBlob=SEED_BLOB, block=41, sourceRecords=130, sectors=38,
                    coordinates=1616, emittedRecords=764, templates=33, batches=required,
                    chunks=[dict(sectors=len(c), coordinates=sum(s["coords"] for s in c),
                                 records=sum(len(s["expected"]) for s in c)) for c in chunks],
                    modules=modules)
    (out/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    print(json.dumps(manifest,indent=2))


if __name__ == "__main__":
    generate(*map(Path, sys.argv[1:]))
