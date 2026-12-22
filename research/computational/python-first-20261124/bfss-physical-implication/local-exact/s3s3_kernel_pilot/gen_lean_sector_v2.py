"""Emit a Lean 4 core-only module (v2: memory-bounded) verifying by `decide +kernel` the sector-k contributions of
the S3|S3 pilot:  bil(sbar_k, Z_k^6 s_k) = V_k  and  bil(sbar_k, s_k) = N_k  (mod p, weights alpha!).
Vectors are balanced binary trees of 64-slot leaves (32-bit slots), so a coordinate lookup touches O(log n) small
numbers (v1 shifted one whole packed vector per lookup and exhausted memory in sector 3). Z_k is row-major sparse data
in 64-bit slots, in chunks of at most 64 slots (per row: a count, then entries col + 2^16 * val).
Usage: python3 -I gen_lean_sector_v2.py K OUTDIR."""
import os, sys, pickle, math
sys.set_int_max_str_digits(0)
k = int(sys.argv[1]); out = sys.argv[2]
D = pickle.load(open(os.path.join(os.environ.get("TMPDIR", "/tmp"), "s3s3_pilot_sectors.pkl"), "rb"))
P = D["prime"]; S = D["sectors"][k]; n = len(S["s"])
nleaf = (n + 63) // 64; depth = max(0, math.ceil(math.log2(nleaf))) if nleaf > 1 else 0
def leaves(v): return [sum(int(x) << (32 * j) for j, x in enumerate(v[64*i:64*i+64])) for i in range(nleaf)]
chunks, cur, cur_rows, cur_slots = [], [], 0, 0
for row in S["rows"]:
    slots = [len(row)] + [c + (v << 16) for c, v in row]
    if cur_slots + len(slots) > 64 and cur_rows:
        chunks.append((cur_rows, cur)); cur, cur_rows, cur_slots = [], 0, 0
    cur += slots; cur_rows += 1; cur_slots += len(slots)
if cur_rows: chunks.append((cur_rows, cur))
def pack64(v): return sum(int(x) << (64 * j) for j, x in enumerate(v))
L = [f"/-! S3|S3 kernel pilot v2, sector {k} (dim {n}, nnz {S['nnz']}, {len(chunks)} chunks, tree depth {depth}).",
     "Core Lean only; checked with `decide +kernel`; no native_decide. -/",
     "set_option maxHeartbeats 0", "set_option maxRecDepth 1000000", f"namespace S3S3PilotV2Sector{k}",
     f"def P : Nat := {P}",
     "inductive VT where", "  | leaf : Nat → VT", "  | node : VT → VT → VT",
     "def tget : VT → Nat → Nat → Nat",
     "  | .leaf v, _, _ => v",
     "  | .node l r, d + 1, c => if (c >>> d) % 2 = 0 then tget l d c else tget r d c",
     "  | .node _ _, 0, _ => 0",
     f"def get (x : VT) (j : Nat) : Nat := (tget x {depth} (j / 64) >>> (32 * (j % 64))) % 4294967296",
     "def build : Nat → List Nat → VT × List Nat",
     "  | 0, [] => (.leaf 0, [])",
     "  | 0, v :: vs => (.leaf v, vs)",
     "  | d + 1, l => let a := build d l; let b := build d a.2; (.node a.1 b.1, b.2)",
     "def packLeaf : Nat → List Nat → Nat × List Nat",
     "  | 0, l => (0, l)",
     "  | _ + 1, [] => (0, [])",
     "  | m + 1, v :: vs => let r := packLeaf m vs; (v + (r.1 <<< 32), r.2)",
     "def toLeaves : Nat → List Nat → List Nat",
     "  | 0, _ => []",
     "  | _ + 1, [] => []",
     "  | f + 1, l => let r := packLeaf 64 l; r.1 :: toLeaves f r.2",
     "def rowSum : Nat → Nat → VT → Nat × Nat",
     "  | 0, c, _ => (0, c)",
     "  | m + 1, c, x =>",
     "    let e := c % 18446744073709551616",
     "    let r := rowSum m (c / 18446744073709551616) x",
     "    (((e / 65536) * get x (e % 65536) + r.1) % P, r.2)",
     "def chunkRows : Nat → Nat → VT → List Nat",
     "  | 0, _, _ => []",
     "  | m + 1, c, x =>",
     "    let rs := rowSum (c % 18446744073709551616) (c / 18446744073709551616) x",
     "    rs.1 :: chunkRows m rs.2 x",
     "def applyZ : List (Nat × Nat) → VT → List Nat",
     "  | [], _ => []",
     "  | (m, c) :: cs, x => chunkRows m c x ++ applyZ cs x",
     "def bil : Nat → VT → VT → VT → Nat",
     "  | 0, _, _, _ => 0",
     "  | j + 1, a, b, w => (get w j * get a j % P * get b j + bil j a b w) % P"]
for i, (m, c) in enumerate(chunks): L.append(f"def c{i} : Nat := 0x{pack64(c):x}")
L.append("def Zk : List (Nat × Nat) := [" + ", ".join(f"({m}, c{i})" for i, (m, _) in enumerate(chunks)) + "]")
for nm in ("s", "sbar", "w"):
    L.append(f"def {nm}L : List Nat := [" + ", ".join(f"0x{v:x}" for v in leaves(S[nm])) + "]")
    L.append(f"def {nm} : VT := (build {depth} {nm}L).1")
L.append(f"def z (x : VT) : VT := (build {depth} (toLeaves {nleaf} (applyZ Zk x))).1")
L.append(f"theorem norm_value : bil {n} sbar s w = {S['N']} := by decide +kernel")
L.append(f"theorem s3s3_value : bil {n} sbar (z (z (z (z (z (z s)))))) w = {S['V']} := by decide +kernel")
L.append(f"end S3S3PilotV2Sector{k}")
os.makedirs(out, exist_ok=True)
open(os.path.join(out, f"S3S3PilotV2Sector{k}.lean"), "w").write("\n".join(L) + "\n")
print("sector", k, "chunks", len(chunks), "leaves", nleaf, "depth", depth)
