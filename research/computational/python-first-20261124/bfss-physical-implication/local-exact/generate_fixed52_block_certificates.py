#!/usr/bin/env python3
"""Deterministic FIXED52-R certificate source generator, not a trusted prover.

Run from the repository root. Every chunk, original text equality, boundary
transition, and coverage theorem is independently checked by Lean. Generated
modules and their hashes are retained in the CI evidence, not checked in yet.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
MODULE = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler"
REL = Path("lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler")
SEED = REL / "BFSSFixed52SeedData.lean"
DEST = REL / "Fixed52BlockCertificates"
AUDIT = Path("lean/diagnostics/BFSSFixed52AllBlocksAudit.lean")
EXPECTED_SEED_BLOB = "ea83d318f36e1a2f169169dffc7b5a6efcebda46"
CHUNK_RECORDS = 10
BLOCKS_PER_SHARD = 4

HEADER = """set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
"""
HELPER = """private theorem blockCheck_of_text (b : ℕ) (s : String)
    (he : (seedBlocks[b]?.getD "") = s)
    (hc : checkBlockFrom 0 s.toList = true) : blockCheck b = true := by
  unfold blockCheck
  rw [he]
  exact hc

private theorem rangeSingle (b : ℕ) (h : blockCheck b = true) :
    ∀ k : ℕ, b ≤ k → k < b + 1 → blockCheck k = true := by
  intro k hl hu
  have hk : k = b := by omega
  rw [hk]
  exact h

private theorem rangeJoin (lo mid hi : ℕ)
    (hl : ∀ k : ℕ, lo ≤ k → k < mid → blockCheck k = true)
    (hr : ∀ k : ℕ, mid ≤ k → k < hi → blockCheck k = true) :
    ∀ k : ℕ, lo ≤ k → k < hi → blockCheck k = true := by
  intro k hlow hhigh
  by_cases h : k < mid
  · exact hl k hlow h
  · exact hr k (by omega) hhigh

"""
RANGE_HELPER = HELPER[HELPER.index("private theorem rangeSingle"):]

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def suffix(chunks, start):
    return " ++\n      ".join([json.dumps(s) for s in chunks[start:]] + ['""'])

def block_source(b, raw):
    prefix = f"b{b:03d}"
    root = f"fixedSeed_block{b:03d}_check"
    if b == 41:
        return (f"theorem {root} : blockCheck 41 = true := fixedSeed_block41_check\n"
                f"#print axioms {root}\n\n")
    chunks = [raw[i:i + 6 * CHUNK_RECORDS] for i in range(0, len(raw), 6 * CHUNK_RECORDS)]
    bounds = [0] + [int(s[-6:-2], 16) + 1 for s in chunks]
    lines = []
    for i, s in enumerate(chunks):
        lines.append(f"""private theorem {prefix}_chunk{i} :
    checkBlockTo {bounds[i]} {bounds[i+1]} "{s}".toList = true := by
  decide +kernel
""")
    lines.append(f"""private theorem {prefix}_text :
    (seedBlocks[{b}]?.getD "") =
      {suffix(chunks, 0)} := by
  decide +kernel
""")
    lines.append(f'private theorem {prefix}_empty : checkBlockFrom {bounds[-1]} "".toList = true := rfl\n')
    for i in reversed(range(len(chunks))):
        tail = f"{prefix}_empty" if i == len(chunks)-1 else f"{prefix}_tail{i+1}"
        lines.append(f"""private theorem {prefix}_tail{i} :
    checkBlockFrom {bounds[i]} ({suffix(chunks, i)}).toList = true :=
  checkBlockTo_string_append {bounds[i]} {bounds[i+1]} "{chunks[i]}"
    ({suffix(chunks, i+1)}) {prefix}_chunk{i} {tail}
""")
    lines.append(f"""theorem {root} : blockCheck {b} = true :=
  blockCheck_of_text {b} _ {prefix}_text {prefix}_tail0
#print axioms {root}
""")
    return "\n".join(lines) + "\n"

def range_prop(lo, hi):
    return f"∀ k : ℕ, {lo} ≤ k → k < {hi} → blockCheck k = true"

def combine_ranges(ranges, prefix):
    """Every node is an explicit application; no search over a large literal."""
    result = []
    while len(ranges) > 1:
        assert len(ranges) % 2 == 0
        nxt = []
        for (lo, mid, left), (mid2, hi, right) in zip(ranges[::2], ranges[1::2]):
            assert mid == mid2
            name = f"{prefix}_{lo:03d}_{hi:03d}"
            result.append(f"private theorem {name} : {range_prop(lo, hi)} :=\n"
                          f"  rangeJoin {lo} {mid} {hi} {left} {right}\n")
            nxt.append((lo, hi, name))
        ranges = nxt
    return "\n".join(result), ranges[0][2]

def main():
    # CI supplies an explicit repository path and output manifest.
    root, manifest_path = map(Path, sys.argv[1:])
    raw = (root / SEED).read_bytes()
    assert git_blob(raw) == EXPECTED_SEED_BLOB
    blocks = re.findall(r'"([0-9a-f]*)"', raw.decode("utf-8"))
    assert len(blocks) == 256 and sum(len(s)//6 for s in blocks) == 19136
    assert all(s and len(s) % 6 == 0 for s in blocks)
    files = []
    def write(path, content, roots):
        p = root / path
        p.parent.mkdir(parents=True, exist_ok=True)
        assert not p.exists(), f"Refusing to overwrite {p}"
        data = content.encode("utf-8")
        p.write_bytes(data)
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b", content)
        assert re.findall(r"(?m)^#print axioms (\S+)$", content) == roots
        files.append({"path": str(path), "sha256": digest(data), "blob": git_blob(data),
                      "roots": roots})
    ranges = []
    for lo in range(0, 256, BLOCKS_PER_SHARD):
        hi = lo + BLOCKS_PER_SHARD
        shard = f"Shard{lo//BLOCKS_PER_SHARD:02d}"
        name = f"fixedSeed_range{lo:03d}_{hi:03d}"
        content = f"import {MODULE}.BFSSFixed52BlockCheck\n\n" + HEADER + HELPER
        roots = []
        local_ranges = []
        for b in range(lo, hi):
            content += block_source(b, blocks[b])
            block = f"fixedSeed_block{b:03d}_check"
            single = f"single_{b:03d}"
            content += f"private theorem {single} : {range_prop(b, b+1)} :=\n  rangeSingle {b} {block}\n\n"
            roots.append(block)
            local_ranges.append((b, b+1, single))
        join, result = combine_ranges(local_ranges, "joined")
        content += join + f"\ntheorem {name} : {range_prop(lo, hi)} := {result}\n#print axioms {name}\n\nend FCP.BFSSFixed52\n"
        roots.append(name)
        write(DEST / f"{shard}.lean", content, roots)
        ranges.append((lo, hi, name))
    content = "".join(f"import {MODULE}.Fixed52BlockCertificates.Shard{i:02d}\n"
                      for i in range(64)) + "\n" + HEADER + RANGE_HELPER
    join, result = combine_ranges(ranges, "joinedAll")
    content += join + f"""
theorem fixedSeed_all_blocks_check (b : Fin 256) : blockCheck b.val = true :=
  {result} b.val (Nat.zero_le _) b.isLt

#print axioms fixedSeed_all_blocks_check

theorem fixedSeed_all_blocks_ordered (b : Fin 256) : orderedBlock b.val :=
  (blockCheck_sound b.val (fixedSeed_all_blocks_check b)).1

#print axioms fixedSeed_all_blocks_ordered

theorem fixedSeed_all_blocks_bounded (b : Fin 256) :
    ∀ r ∈ blockRecords (seedBlocks[b.val]?.getD "").toList, r.1 < 65536 :=
  (blockCheck_sound b.val (fixedSeed_all_blocks_check b)).2

#print axioms fixedSeed_all_blocks_bounded

end FCP.BFSSFixed52
"""
    write(DEST / "All.lean", content,
          ["fixedSeed_all_blocks_check", "fixedSeed_all_blocks_ordered", "fixedSeed_all_blocks_bounded"])
    audit = f"""import {MODULE}.Fixed52BlockCertificates.All
import diagnostics.BFSSFixed52BlockCheckAudit

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G

attribute [local irreducible] pairedAlgebraData planeOutputSupport residualReal residualImag
attribute [local irreducible] recordSeed blockCheck orderedBlock

theorem original_fixed52_all_checked_blocks_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (h : ∀ m : Fin (2 ^ 24), m.val ∈ planeOutputSupport i →
      residualReal recordSeed i m = 0 ∧ residualImag recordSeed i m = 0) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  apply original_fixed52_checked_blocks_annihilation i hi
  · exact fixedSeed_all_blocks_check
  · exact h

#print axioms original_fixed52_all_checked_blocks_annihilation

end
end FCP.BFSSFixed52Independent
"""
    write(AUDIT, audit, ["original_fixed52_all_checked_blocks_annihilation"])
    manifest_path.write_text(json.dumps({"seed_blob": EXPECTED_SEED_BLOB, "blocks": 256,
        "records": 19136, "blocks_per_shard": BLOCKS_PER_SHARD, "chunk_records": CHUNK_RECORDS,
        "files": files}, indent=2) + "\n", encoding="utf-8")
    print(f"Generated {len(files)} modules; {sum(len(f['roots']) for f in files)} axiom roots.")

if __name__ == "__main__":
    main()
