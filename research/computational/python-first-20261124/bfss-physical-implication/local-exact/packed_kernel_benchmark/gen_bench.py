"""Generate the packed-integer kernel micro-benchmark sources (core Lean only, no Mathlib).
Owner authorization 2026-12-21 20:32: <= 15 min total, <= 4 GB, 100x threshold.
Datasets: random residues (seed 20261221) for dot products; the exact S3|S3 sector-2 operator
mod p ($TMPDIR/s3s3_pilot_sectors.pkl, from precheck_s3s3.py) for sparse matrix-vector products.
Writes OUT/<name>.lean and OUT/expected.json. Usage: gen_bench.py OUT [n_dot] [K...]"""
import sys, os, json, random, pickle, hashlib
OUT = sys.argv[1]; os.makedirs(OUT, exist_ok=True)
NDOT = int(sys.argv[2]) if len(sys.argv) > 2 else 10000
KS = [int(k) for k in sys.argv[3:]] or [16, 64]
P = 2147483497
sys.set_int_max_str_digits(0)
H = lambda z: f"0x{z:x}" if z >= 1 << 64 else str(z)   # big literals in hex
rng = random.Random(20261221)
PRE = """set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PB
inductive T where
  | leaf : Nat → T
  | node : Nat → T → T → T
  deriving DecidableEq
def P : Nat := 2147483497
def dotT : T → T → Nat
  | .leaf a, .leaf b => a * b % P
  | .node _ l r, .node _ l' r' => (dotT l l' + dotT r r') % P
  | _, _ => 0
def packT (B : Nat) : T → Nat
  | .leaf a => a
  | .node k l r => packT B l + (packT B r <<< (B * k))
"""
def tree(vals):
    if len(vals) == 1: return f"(.leaf {H(vals[0])})"
    h = len(vals) // 2
    return f"(.node {h} {tree(vals[:h])} {tree(vals[h:])})"
def write(name, body):
    path = os.path.join(OUT, name + ".lean")
    open(path, "w").write(PRE + body + "\nend PB\n")
    return hashlib.sha256(open(path, "rb").read()).hexdigest()
exp, shas = {}, {}
# ---- dot products ----
u = [rng.randrange(P) for _ in range(NDOT)]; v = [rng.randrange(P) for _ in range(NDOT)]
d = sum(a * b for a, b in zip(u, v)) % P
B = 80; assert NDOT * (P - 1) ** 2 < 2 ** B
data = f"def U : T := {tree(u)}\ndef V : T := {tree(v)}\ndef Vr : T := {tree(v[::-1])}\n"
shas["dot_data"] = write("dot_data", data + "theorem t : True := trivial\n")
shas["dot_base"] = write("dot_base", data + f"theorem t : dotT U V = {d} := by decide +kernel\n")
shas["dot_pack"] = write("dot_pack", data + f"theorem t : ((packT {B} U * packT {B} Vr) >>> ({B} * {NDOT - 1})) % 2 ^ {B} % P = {d} := by decide +kernel\n")
Up = sum(a << (B * i) for i, a in enumerate(u)); Vp = sum(b << (B * i) for i, b in enumerate(v[::-1]))
lit = f"def Up : Nat := {H(Up)}\ndef Vp : Nat := {H(Vp)}\n"
shas["dot_lit_data"] = write("dot_lit_data", lit + "theorem t : True := trivial\n")
shas["dot_lit"] = write("dot_lit", lit + f"theorem t : ((Up * Vp) >>> ({B} * {NDOT - 1})) % 2 ^ {B} % P = {d} := by decide +kernel\n")
shas["dot_packcheck"] = write("dot_packcheck", data + lit + f"theorem t : packT {B} U = Up ∧ packT {B} Vr = Vp := by decide +kernel\n")
exp["dot"] = {"n": NDOT, "B": B, "value_mod_p": d}
# ---- signed exact dot product ----
su = [rng.randrange(-2 ** 30, 2 ** 30) for _ in range(NDOT)]; sv = [rng.randrange(-2 ** 30, 2 ** 30) for _ in range(NDOT)]
sd = sum(a * b for a, b in zip(su, sv)); SB = 80; assert 2 * NDOT * 2 ** 60 < 2 ** SB
pos = lambda xs: [max(x, 0) for x in xs]; neg = lambda xs: [max(-x, 0) for x in xs]
sdata = (f"def Up' : T := {tree(pos(su))}\ndef Un' : T := {tree(neg(su))}\n"
         f"def Vp' : T := {tree(pos(sv)[::-1])}\ndef Vn' : T := {tree(neg(sv)[::-1])}\n"
         f"def coef (a b : Nat) : Nat := ((a * b) >>> ({SB} * {NDOT - 1})) % 2 ^ {SB}\n"
         f"def sdot : Int := (Int.ofNat (coef (packT {SB} Up') (packT {SB} Vp')) + Int.ofNat (coef (packT {SB} Un') (packT {SB} Vn')))"
         f" - (Int.ofNat (coef (packT {SB} Up') (packT {SB} Vn')) + Int.ofNat (coef (packT {SB} Un') (packT {SB} Vp')))\n")
shas["signed_pack"] = write("signed_pack", sdata + f"theorem t : sdot = {sd} := by decide +kernel\n")
shas["signed_neg"] = write("signed_neg", sdata + f"theorem t : sdot = {sd + 1} := by decide +kernel\n")
# baseline signed (Int leaves)
IT = """inductive IT where
  | leaf : Int → IT
  | node : IT → IT → IT
def idot : IT → IT → Int
  | .leaf a, .leaf b => a * b
  | .node l r, .node l' r' => idot l l' + idot r r'
  | _, _ => 0
"""
def itree(vals):
    if len(vals) == 1: return f"(.leaf ({vals[0]}))"
    h = len(vals) // 2
    return f"(.node {itree(vals[:h])} {itree(vals[h:])})"
shas["signed_base"] = write("signed_base", IT + f"def SU : IT := {itree(su)}\ndef SV : IT := {itree(sv)}\ntheorem t : idot SU SV = {sd} := by decide +kernel\n")
exp["signed"] = {"n": NDOT, "B": SB, "value": str(sd)}
# ---- sparse mat-vec, S3|S3 sector 2 ----
Dp = pickle.load(open(os.path.join(os.environ.get("TMPDIR", "/tmp"), "s3s3_pilot_sectors.pkl"), "rb"))
assert Dp["prime"] == P
S = Dp["sectors"][2]; n = len(S["rows"])
MVROWS = int(os.environ.get("MVROWS", n)); rows = S["rows"][:MVROWS]  # row block (input elaboration dominates)
nnz = sum(len(r) for r in rows); maxr = max(len(r) for r in rows)
MV = """inductive R where
  | e : Nat → Nat → R
  | n : R → R → R
inductive M where
  | row : R → M
  | n : M → M → M
def get : T → Nat → Nat
  | .leaf a, _ => a
  | .node k l r, i => if i < k then get l i else get r (i - k)
def rowDot (x : T) : R → Nat
  | .e c a => a * get x c
  | .n l r => rowDot x l + rowDot x r
def mvRed (x : T) : M → T
  | .row r => .leaf (rowDot x r % P)
  | .n l r => .node 0 (mvRed x l) (mvRed x r)
def mvRaw (x : T) : M → T
  | .row r => .leaf (rowDot x r)
  | .n l r => .node 0 (mvRaw x l) (mvRaw x r)
def red (W : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, Y => Y % 2 ^ W % P + (red W k (Y >>> W) <<< W)
def mapRed (W K : Nat) : T → T
  | .leaf a => .leaf (red W K a)
  | .node k l r => .node k (mapRed W K l) (mapRed W K r)
def packLanes (W : Nat) : T → T   -- leaves are lane trees encoded as T.node/leaf? (see LX)
  | t => t
inductive LX where
  | leaf : T → LX
  | node : Nat → LX → LX → LX
def packX (W : Nat) : LX → T
  | .leaf t => .leaf (packT W t)
  | .node k l r => .node k (packX W l) (packX W r)
"""
def rtree(r):
    if len(r) == 1: c, a = r[0]; return f"(.e {c} {a % P})"
    h = len(r) // 2; return f"(.n {rtree(r[:h])} {rtree(r[h:])})"
def mtree(rs):
    if len(rs) == 1: return f"(.row {rtree(rs[0])})"
    h = len(rs) // 2; return f"(.n {mtree(rs[:h])} {mtree(rs[h:])})"
def otree(vals):
    if len(vals) == 1: return f"(.leaf {H(vals[0])})"
    h = len(vals) // 2; return f"(.node 0 {otree(vals[:h])} {otree(vals[h:])})"
Mdef = f"def A : M := {mtree(rows)}\n"
x = [rng.randrange(P) for _ in range(n)]
y = [sum((a % P) * x[c] for c, a in r) % P for r in rows]
shas["mv_data"] = write("mv_data", MV + Mdef + f"def X : T := {tree(x)}\ntheorem t : True := trivial\n")
shas["mv_base"] = write("mv_base", MV + Mdef + f"def X : T := {tree(x)}\ntheorem t : mvRed X A = {otree(y)} := by decide +kernel\n")
exp["mv"] = {"n_cols": n, "rows": len(rows), "nnz": nnz, "max_row_nnz": maxr}
for K in KS:
    W = 62 + maxr.bit_length() + 1; assert maxr * (P - 1) ** 2 < 2 ** W
    xs = [[rng.randrange(P) for _ in range(n)] for _ in range(K)]
    Xp = [sum(xs[k][j] << (W * k) for k in range(K)) for j in range(n)]
    Yraw = [sum((a % P) * Xp[c] for c, a in r) for r in rows]
    Yred = [sum((sum((a % P) * xs[k][c] for c, a in r) % P) << (W * k) for k in range(K)) for r in rows]
    lx = lambda js: (f"(.leaf {tree([xs[k][js[0]] for k in range(K)])})" if len(js) == 1 else
                     f"(.node {len(js)//2} {lx(js[:len(js)//2])} {lx(js[len(js)//2:])})")
    lit_in = f"def XP : T := {tree(Xp)}\n"
    shas[f"lane{K}_data_lit"] = write(f"lane{K}_data_lit", MV + Mdef + lit_in + "theorem t : True := trivial\n")
    shas[f"lane{K}_raw_lit"] = write(f"lane{K}_raw_lit", MV + Mdef + lit_in + f"theorem t : mvRaw XP A = {otree(Yraw)} := by decide +kernel\n")
    shas[f"lane{K}_red_lit"] = write(f"lane{K}_red_lit", MV + Mdef + lit_in + f"theorem t : mapRed {W} {K} (mvRaw XP A) = {otree(Yred)} := by decide +kernel\n")
    exp[f"lane{K}"] = {"K": K, "W": W, "lane_bits_max_used": max(max(((Yraw[i] >> (W * k)) & ((1 << W) - 1)).bit_length() for k in range(K)) for i in range(len(rows)))}
json.dump({"expected": exp, "sha256": shas}, open(os.path.join(OUT, "expected.json"), "w"), indent=1)
print(json.dumps(exp))
