"""Exact modular precheck for the S3|S3 kernel pilot (fixture (1,2,3)), evidence C (exact mod p).
Model seed s mod p (standard embedding i -> i_p) and sbar = image of conj(s) (conjugate embedding i -> -i_p), both as
null vectors of the exact uniqueness system (each up to its own scale); Z = sum_a d_a K_{a,a} as an exact model
derivation mod p. Check:  B(sbar, Z^6 s) == 8 * c * B(sbar, s)  (mod p), where B(u, v) = sum_m alpha!(m) u_m v_m and
c = native exact core_gram['S3|S3'] at (1,2,3) (o5_exact_modular/mass_exact_certificates/mass_exact_123.json).
The ratio is independent of both scales. Writes the Lean pilot data (Z triplets, s, sbar, weights, target) to pilot_data.json."""
import os, sys, json, math, numpy as np
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__)); red = os.path.join(here, '..', 'o5_singlet_reduction'); sys.path.insert(0, red)
src = open(os.path.join(red, "exact_uniqueness_certificate.py")).read()
src = src.replace('json.dump(report', 'pass  # json.dump(report')
def run(conj):
    s_ = src if not conj else src.replace("P_ = 2147483497; I_P = 1731803418;", "P_ = 2147483497; I_P = 2147483497 - 1731803418;")
    assert s_ != src or not conj
    ns = {"__file__": os.path.join(red, "exact_uniqueness_certificate.py"), "__name__": "euc"}
    old = sys.argv; sys.argv = [os.path.join(red, "exact_uniqueness_certificate.py")]
    cwd = os.getcwd(); os.chdir(red)
    try: exec(compile(s_, "euc", "exec"), ns)
    finally: os.chdir(cwd); sys.argv = old
    return ns
def seed_vec(ns):
    P_ = ns["P_"]; ker = ns["ker"]; assert len(ker) == 1, "expected nullity 1"
    coef = [int(t) for t in ker[0]]; mk = ns["model_kernels"]; vec = {}
    c = 0
    for k in range(7):
        basis, zero, kk = mk[k]
        for kv in kk:
            for j, z in enumerate(zero):
                x = int(kv[j])
                if x: vec[(k, int(z))] = (vec.get((k, int(z)), 0) + coef[c] * x) % P_
            c += 1
    assert c == len(coef); return vec
ns = run(False); nsb = run(True)
P_ = ns["P_"]; I_P = ns["I_P"]
s = seed_vec(ns); sb = seed_vec(nsb)
# exact Z(1,2,3) on the model, standard embedding
d = (1, 2, 3); perm, sign = ns["perm"], ns["sign"]
def Kint(a, i):
    A = np.zeros((48, 48), dtype=object)
    for bb in range(16): A[16*((a+1)%3) + bb, 16*((a+2)%3) + perm[i][bb]] = sign[i][bb]
    return A
h = [[0]*6 for _ in range(6)]
for a in range(3):
    ha = ns["h_of"](Kint(a, a))
    for l in range(6):
        for lp in range(6): h[l][lp] = (h[l][lp] + d[a] * I_P * ha[l][lp]) % P_
lam_op, sym_apply = ns["lam_op"], ns["sym_apply"]
sectors = {}
for k in range(7):
    basis = ns["model_kernels"][k][0]; idx = {m: n for n, m in enumerate(basis)}
    Lm = lam_op(h, k); sectors[k] = (basis, idx, Lm)
def Z(vec):
    out = {}
    for k in range(7):
        basis, idx, Lm = sectors[k]; part = {z: v for (kk, z), v in vec.items() if kk == k}
        if not part: continue
        res = sym_apply(Lm, k, basis, idx, part)
        for n_, v in res.items():
            if v % P_: out[(k, int(n_))] = (out.get((k, int(n_)), 0) + v) % P_
    return out
def wt(m): 
    from collections import Counter
    return math.prod(math.factorial(c) for c in Counter(m).values())
def B(u, v): return sum(u[key] * v.get(key, 0) % P_ * wt(sectors[key[0]][0][key[1]]) for key in u) % P_
y = s
for _ in range(6): y = Z(y)
c = F(json.load(open(os.path.join(here, '..', 'o5_exact_modular', 'mass_exact_certificates', 'mass_exact_123.json')))['core_gram']['S3|S3'])
cp = c.numerator % P_ * pow(c.denominator % P_, P_ - 2, P_) % P_
lhs = B(sb, y); rhs = 8 * cp % P_ * B(sb, s) % P_
ok = lhs == rhs
print({"prime": P_, "seed_support": len(s), "sbar_support": len(sb), "B(sbar,s)!=0": B(sb, s) != 0, "check_S3S3_exact_mod_p": ok}, flush=True)
assert ok, "model does not reproduce the native exact S3|S3 mod p"
json.dump({"prime": P_, "fixture": "123", "c_S3S3": str(c), "target_ratio_mod_p": 8 * cp % P_,
           "h6_mod_p": h, "s": [[k, z, v] for (k, z), v in s.items()], "sbar": [[k, z, v] for (k, z), v in sb.items()]},
          open(os.path.join(here, "pilot_data.json"), "w"))
# ---- per-sector data for the Lean pilot: row-major sparse Z_k, packed vectors, per-sector values ----
import pickle
sec = {}
for k in range(7):
    basis, idx, Lm = sectors[k]; nb = len(basis)
    cols = []
    for cidx in range(nb):
        r = sym_apply(Lm, k, basis, idx, {cidx: 1})
        cols.append({int(rr): v % P_ for rr, v in r.items() if v % P_})
    rows = [[] for _ in range(nb)]
    for cidx, col in enumerate(cols):
        for rr, v in col.items(): rows[rr].append((cidx, v))
    sk = [s.get((k, j), 0) for j in range(nb)]; sbk = [sb.get((k, j), 0) for j in range(nb)]; wk = [wt(basis[j]) % P_ for j in range(nb)]
    yk = sk[:]
    for _ in range(6): yk = [sum(v * yk[cc] for cc, v in row) % P_ for row in rows]
    Vk = sum(wk[j] * sbk[j] % P_ * yk[j] for j in range(nb)) % P_; Nk = sum(wk[j] * sbk[j] % P_ * sk[j] for j in range(nb)) % P_
    sec[k] = {"rows": rows, "s": sk, "sbar": sbk, "w": wk, "V": Vk, "N": Nk, "nnz": sum(len(r) for r in rows)}
    print("sector", k, "dim", nb, "nnz", sec[k]["nnz"], "V", Vk, "N", Nk, flush=True)
assert sum(sec[k]["V"] for k in range(7)) % P_ == 8 * cp % P_ * (sum(sec[k]["N"] for k in range(7)) % P_) % P_
pickle.dump({"prime": P_, "target_ratio": 8 * cp % P_, "sectors": sec}, open(os.path.join(os.environ.get("TMPDIR", "/tmp"), "s3s3_pilot_sectors.pkl"), "wb"))
print("sector decomposition consistent", flush=True)
