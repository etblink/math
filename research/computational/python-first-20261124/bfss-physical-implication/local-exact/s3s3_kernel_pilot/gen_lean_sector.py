"""Emit a Lean 4 core-only module verifying, by `decide +kernel`, the sector-k contributions of the S3|S3 pilot:
  bil (sbar_k, Z_k^6 s_k) = V_k  and  bil (sbar_k, s_k) = N_k   (mod p, weights alpha!),
from packed data: vectors in 32-bit slots of one Nat; the row-major sparse Z_k in 64-bit slots split into chunks of at
most 64 slots (per row: a count slot, then entries col + 2^16 * val). Usage: python3 -I gen_lean_sector.py K OUTDIR."""
import os, sys, pickle
sys.set_int_max_str_digits(0)
k = int(sys.argv[1]); out = sys.argv[2]
D = pickle.load(open(os.path.join(os.environ.get("TMPDIR", "/tmp"), "s3s3_pilot_sectors.pkl"), "rb"))
P = D["prime"]; S = D["sectors"][k]; n = len(S["s"])
def pack32(v): return sum(int(x) << (32 * j) for j, x in enumerate(v))
chunks, cur, cur_rows, cur_slots = [], [], 0, 0
for row in S["rows"]:
    slots = [len(row)] + [c + (v << 16) for c, v in row]
    if cur_slots + len(slots) > 64 and cur_rows:
        chunks.append((cur_rows, cur)); cur, cur_rows, cur_slots = [], 0, 0
    cur += slots; cur_rows += 1; cur_slots += len(slots)
if cur_rows: chunks.append((cur_rows, cur))
def pack64(v): return sum(int(x) << (64 * j) for j, x in enumerate(v))
L = [f"/-! S3|S3 kernel pilot, sector {k} (dim {n}, nnz {S['nnz']}, {len(chunks)} chunks). Core Lean only; no native_decide. -/",
     "set_option maxHeartbeats 0", "set_option maxRecDepth 1000000", f"namespace S3S3PilotSector{k}",
     f"def P : Nat := {P}",
     "def get (V j : Nat) : Nat := (V >>> (32 * j)) % 4294967296",
     "def rowSum : Nat → Nat → Nat → Nat × Nat",
     "  | 0, c, _ => (0, c)",
     "  | m + 1, c, x =>",
     "    let e := c % 18446744073709551616",
     "    let r := rowSum m (c / 18446744073709551616) x",
     "    (((e / 65536) * get x (e % 65536) + r.1) % P, r.2)",
     "def chunkRows : Nat → Nat → Nat → Nat → Nat → Nat",
     "  | 0, _, _, _, y => y",
     "  | m + 1, c, x, r, y =>",
     "    let rs := rowSum (c % 18446744073709551616) (c / 18446744073709551616) x",
     "    chunkRows m rs.2 x (r + 1) (y + (rs.1 <<< (32 * r)))",
     "def applyZ : List (Nat × Nat) → Nat → Nat → Nat → Nat",
     "  | [], _, _, y => y",
     "  | (m, c) :: cs, x, r, y => applyZ cs x (r + m) (chunkRows m c x r y)",
     "def bil : Nat → Nat → Nat → Nat → Nat",
     "  | 0, _, _, _ => 0",
     "  | j + 1, a, b, w => (get w j * get a j % P * get b j + bil j a b w) % P"]
for i, (m, c) in enumerate(chunks): L.append(f"def c{i} : Nat := 0x{pack64(c):x}")
L.append("def Zk : List (Nat × Nat) := [" + ", ".join(f"({m}, c{i})" for i, (m, _) in enumerate(chunks)) + "]")
L.append(f"def s : Nat := 0x{pack32(S['s']):x}")
L.append(f"def sbar : Nat := 0x{pack32(S['sbar']):x}")
L.append(f"def w : Nat := 0x{pack32(S['w']):x}")
L.append("def z (x : Nat) : Nat := applyZ Zk x 0 0")
L.append(f"theorem norm_value : bil {n} sbar s w = {S['N']} := by decide +kernel")
L.append(f"theorem s3s3_value : bil {n} sbar (z (z (z (z (z (z s)))))) w = {S['V']} := by decide +kernel")
L.append(f"end S3S3PilotSector{k}")
os.makedirs(out, exist_ok=True)
open(os.path.join(out, f"S3S3PilotSector{k}.lean"), "w").write("\n".join(L) + "\n")
print("sector", k, "chunks", len(chunks), "bytes", sum(len(l) for l in L))
