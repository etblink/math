"""Emit a Lean 4 core-only module (v5: checkpointed, shallow recursion, one declaration per row group) verifying by `decide +kernel` the sector-k contributions of
the S3|S3 pilot:  bil(sbar_k, Z_k^6 s_k) = V_k  and  bil(sbar_k, s_k) = N_k  (mod p, weights alpha!).
Vectors are balanced binary trees of 64-slot leaves (32-bit slots), so a coordinate lookup touches O(log n) small
numbers (v1 shifted one whole packed vector per lookup and exhausted memory in sector 3). Z_k is row-major sparse data
in 64-bit slots, in chunks of at most 64 slots (per row: a count, then entries col + 2^16 * val).
v3 adds checkpoints and literal input trees (no tree construction during lookups): the six intermediate vectors Y_j = Z^j s are data, and each step Z Y_j = Y_(j+1) is its own
theorem on a literal input (v2's nested z(z(...)) term was evaluated lazily by the kernel and exhausted memory).
v4 keeps every recursion shallow (depth <= ~140): kernel evaluation of deep structural recursion (brecOn) grew memory
with depth (v3: 2.6 GB for one 8,855-step pairing). Pairing runs over leaves (64 slots each); Z_k is grouped.
v5 checks each step Z Y_(j-1) = Y_j as one theorem per row group, comparing computed rows with the rows read from the
next checkpoint tree (rowsOf), so the chain is bound without extra list literals; kernel memory accumulated within one
declaration in v4 (one sector-3 step exceeded 10 GB as a single theorem, 1.5 GB as 61 group theorems).
Usage: python3 -I gen_lean_sector_v5.py K OUTDIR."""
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
def tree_lit(lv, d):
    """Literal balanced tree with the same shape as `build d` (left-first, zero-padded)."""
    it = iter(lv)
    def rec(d):
        if d == 0:
            v = next(it, 0); return f"(.leaf 0x{v:x})"
        return f"(.node {rec(d - 1)} {rec(d - 1)})"
    return rec(d)
def pack64(v): return sum(int(x) << (64 * j) for j, x in enumerate(v))
L = [f"/-! S3|S3 kernel pilot v5, sector {k} (dim {n}, nnz {S['nnz']}, {len(chunks)} chunks, tree depth {depth}).",
     "Core Lean only; checked with `decide +kernel`; no native_decide. -/",
     "set_option maxHeartbeats 0", "set_option maxRecDepth 1000000", f"namespace S3S3PilotV5Sector{k}",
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
     "def leafBil : Nat → Nat → Nat → Nat → Nat",
     "  | 0, _, _, _ => 0",
     "  | m + 1, a, b, w => ((w % 4294967296) * (a % 4294967296) % P * (b % 4294967296) +",
     "      leafBil m (a / 4294967296) (b / 4294967296) (w / 4294967296)) % P",
     "def bilT : Nat → VT → VT → VT → Nat",
     "  | 0, _, _, _ => 0",
     f"  | i + 1, a, b, w => (leafBil 64 (tget a {depth} i) (tget b {depth} i) (tget w {depth} i) + bilT i a b w) % P",
     "def rowsOf (x : VT) : Nat → Nat → List Nat",
     "  | _, 0 => []",
     "  | r, m + 1 => get x r :: rowsOf x (r + 1) m",
     "def applyG : List (List (Nat × Nat)) → VT → List Nat",
     "  | [], _ => []",
     "  | g :: gs, x => applyZ g x ++ applyG gs x"]
for i, (m, c) in enumerate(chunks): L.append(f"def c{i} : Nat := 0x{pack64(c):x}")
G = max(1, int(len(chunks) ** 0.5) + 1)
groups = [list(range(i, min(i + G, len(chunks)))) for i in range(0, len(chunks), G)]
for gi, g in enumerate(groups):
    L.append(f"def g{gi} : List (Nat × Nat) := [" + ", ".join(f"({chunks[i][0]}, c{i})" for i in g) + "]")
L.append("def Zk : List (List (Nat × Nat)) := [" + ", ".join(f"g{gi}" for gi in range(len(groups))) + "]")
ys = [S["s"]]
for _ in range(6): ys.append([sum(v * ys[-1][cc] for cc, v in row) % P for row in S["rows"]])
for nm, vec in [("sbar", S["sbar"]), ("w", S["w"])] + [(f"Y{j}", ys[j]) for j in range(7)]:
    L.append(f"def {nm}L : List Nat := [" + ", ".join(f"0x{v:x}" for v in leaves(vec)) + "]")
    L.append(f"def {nm} : VT := {tree_lit(leaves(vec), depth)}")
for j in range(1, 7):
    r0 = 0
    for gi, g in enumerate(groups):
        nrows = sum(chunks[i][0] for i in g)
        L.append(f"theorem step{j}_g{gi} : applyZ g{gi} Y{j - 1} = rowsOf Y{j} {r0} {nrows} := by decide +kernel")
        r0 += nrows
    assert r0 == n
L.append(f"theorem norm_value : bilT {nleaf} sbar Y0 w = {S['N']} := by decide +kernel")
L.append(f"theorem s3s3_value : bilT {nleaf} sbar Y6 w = {S['V']} := by decide +kernel")
L.append(f"end S3S3PilotV5Sector{k}")
os.makedirs(out, exist_ok=True)
open(os.path.join(out, f"S3S3PilotV5Sector{k}.lean"), "w").write("\n".join(L) + "\n")
print("sector", k, "chunks", len(chunks), "leaves", nleaf, "depth", depth)
