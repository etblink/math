"""Bind the seed to the Howe model from exact native moments, then recompute the native mass core Gram
in the model and compare with the exact native values (o5_mass_native_check/out_<fixture>.json).
Evidence C (float model; exact native references). Usage: python3 -I model_fit_and_gram.py NATIVE_DIR
MOMENTS_JSON d0 d1 d2 [...more fixtures]"""
import sys, json, itertools, numpy as np
from fractions import Fraction as F
native_dir = sys.argv[1]; sys.argv = [sys.argv[0], native_dir] + sys.argv[2:]
exec(open('howe_model.py').read().split('if __name__')[0])
sys.path.insert(0, native_dir); from h3tensor import ordered
mom = json.load(open(sys.argv[2])); fixtures = [tuple(int(t) for t in sys.argv[3 + 3*j: 6 + 3*j]) for j in range((len(sys.argv) - 3) // 3)]
sectors = [build_sector(k) for k in range(7)]
KEYS = [(a, i) for a in range(3) for i in range(3)]
fit = {}; Svec = []
for k, s in enumerate(sectors):
    I = s.I; r = I.shape[1]; mk = mom[str(k)]
    RK = {key: s.op(hK[key], key) @ I for key in KEYS}
    rows, rhs = [], []
    for p_ in KEYS:
        for q_ in KEYS:
            Nm = np.array([[s.inner(RK[p_][:, p], RK[q_][:, q]) for q in range(r)] for p in range(r)])
            rows.append(Nm.T.ravel()); m = mk["moments"][f"{p_[0]}{p_[1]}|{q_[0]}{q_[1]}"]; rhs.append(float(F(m[0])) + 1j * float(F(m[1])))
    rows.append(np.eye(r).T.ravel()); rhs.append(float(F(mk["norm"])))
    A = np.array(rows); bvec = np.array(rhs); scale = np.abs(bvec).max()
    X, res, rk, sv = np.linalg.lstsq(A / scale, bvec / scale, rcond=None); X = X.reshape(r, r)
    resid = float(np.abs(A @ X.ravel() - bvec).max() / scale)
    herm = float(np.abs(X - X.conj().T).max() / np.abs(X).max())
    ev, vec = np.linalg.eigh((X + X.conj().T) / 2)
    S = I @ (np.sqrt(max(ev[-1], 0)) * vec[:, -1]); Svec.append(S)
    fit[k] = {"r": r, "rank_of_system": int(rk), "rel_residual": resid, "hermiticity_defect": herm,
              "eigs_rel": [float(e / ev[-1]) for e in ev], "norm_model": float(s.inner(S, S).real), "norm_native": mk["norm"]}
print(json.dumps(fit, indent=1))
# ---- model ops for the native core construction ----
def K(w, a, i): return [sectors[k].op(hK[a, i], (a, i)) @ w[k] for k in range(7)]
def lin(*parts):
    out = [np.zeros(len(s.basis), complex) for s in sectors]
    for c, w in parts:
        if c:
            for k in range(7): out[k] = out[k] + complex(c) * w[k]
    return out
def inner(u, w): z = sum(sectors[k].inner(u[k], w[k]) for k in range(7)); return z.real, z.imag
def cores_at(d):
    x = [[d[a] if i == a else 0 for a in range(3)] for i in range(9)]
    s_ = sum(t*t for t in d)
    def Z(w): return lin(*[(d[a], K(w, a, a)) for a in range(3) if d[a]])
    v = Svec; cores = {}; w = v; zp = {0: v}
    for p in range(1, 7): w = Z(w); zp[p] = w
    for p in range(1, 7): cores['S', p] = zp[p]
    zv = zp[1]
    def D(w, dd, c): return lin((d[dd], K(w, c, dd)), (-d[c], K(w, dd, c)))
    Bzv = lin(*[(1, D(D(zv, dd, c), dd, c)) for dd in range(3) for c in range(dd+1, 3)])
    phi = lin((160*s_, zv), (-1, Z(Z(zv))), (-1, Bzv)); w = phi
    for p in range(1, 6):
        w = Z(w); cores['Phi', p] = w
    T = ordered(x); W = {}; groups = {}
    for ((a, b, c), (i, j, k)), t in T.items():
        if (c, k) not in W: W[c, k] = K(v, c, k)
        groups.setdefault((a, i), {}).setdefault((b, j), []).append((int(t), (c, k)))
    outer = []
    for (a, i), g in groups.items():
        inner_v = lin(*[(1, K(lin(*[(t, W[ck]) for t, ck in lst]), b, j)) for (b, j), lst in g.items()])
        outer.append((1, K(inner_v, a, i)))
    H = lin(*outer); w = H
    for p in range(1, 6):
        w = Z(w); cores['H3', p] = w
    return cores
def esc(f, p): return {'S': p, 'Phi': p+1, 'H3': p+3}[f]
def g(f): return 1/330 if f == 'H3' else 1.0
Nn = 8072064; report = {}
for d in fixtures:
    nat = json.load(open(f"{native_dir}/out_{''.join(map(str, d))}.json"))["core_gram"]
    cores = cores_at(d); worst = 0.0; n = 0; worst_abs = 0.0
    for key, val in nat.items():
        A_, B_ = key.split('|'); fa, pa = A_[:-1], int(A_[-1]); fb, pb = B_[:-1], int(B_[-1])
        re_, im_ = inner(cores[fa, pa], cores[fb, pb]); e = esc(fa, pa) + esc(fb, pb)
        mv = 0.0 if e % 2 else re_ / 2**(e//2) * g(fa) * g(fb) / Nn
        nv = float(F(val)); n += 1
        if nv != 0: worst = max(worst, abs(mv - nv) / abs(nv))
        else: worst_abs = max(worst_abs, abs(mv))
    report[str(d)] = {"entries": n, "max_rel_err_nonzero": worst, "max_abs_on_zero_entries": worst_abs}
print(json.dumps(report, indent=1))
json.dump({"fit": fit, "gram_comparison": report}, open("model_fit_and_gram_result.json", "w"), indent=1)
