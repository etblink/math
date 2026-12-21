"""Test the model formula for baryon creation B^dag(T) = sum_L T_L eps^{ABCD} f^dag_{A l1} f^dag_{B l2} f^dag_{C l3} f^dag_{D l4}
on the Spin(6)-singlet sector: Fock action on Phi'(x) vs Phi'(kappa_k * sum_{l} T_l prod_j (l_j ^ x_j)) (float)."""
import os, sys, itertools, numpy as np; sys.argv = ['x', '../o5_mass_native_check']; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fock_sim import *
rng = np.random.default_rng(3)
def perm_sign(p):
    s, p = 1, list(p)
    for i in range(len(p)):
        while p[i] != i: j = p[i]; p[i], p[j] = p[j], p[i]; s = -s
    return s
def baryon_terms(T):
    terms = []
    for L in itertools.product(range(6), repeat=4):
        t = T[L]
        if abs(t) < 1e-15: continue
        for sg in itertools.permutations(range(4)):
            terms.append((t * perm_sign(sg), [(True, 6 * sg[0] + L[0]), (True, 6 * sg[1] + L[1]), (True, 6 * sg[2] + L[2]), (True, 6 * sg[3] + L[3])]))
    return terms
def wedge(l, sub):            # f^dag_l on the k-subset sub (in Lambda(C^6)): (sign, new subset) or None
    if l in sub: return None
    sgn = (-1) ** sum(1 for t in sub if t < l); return sgn, tuple(sorted(sub + (l,)))
def model_baryon(k, T, x, s_in, s_out):
    LB_in, LB_out = lam_basis(k), lam_basis(k + 1); idx_out = {sb: n for n, sb in enumerate(LB_out)}
    y = np.zeros(len(s_out.basis), complex)
    for n in np.nonzero(np.abs(x) > 1e-14)[0]:
        mono = s_in.basis[n]
        for L in itertools.product(range(6), repeat=4):
            t = T[L]
            if abs(t) < 1e-15: continue
            c = t * x[n]; parts = []
            for j in range(4):
                w = wedge(L[j], LB_in[mono[j]])
                if w is None: c = 0; break
                c *= w[0]; parts.append(idx_out[w[1]])
            if c: y[s_out.idx[tuple(sorted(parts))]] += c
    return y
import json
RES = {}
for k in [int(t) for t in os.environ.get("O5_KS", "0,1,2").split(",")]:
    s_in, s_out = build_sector(k), build_sector(k + 1)
    T = np.zeros((6,) * 4)
    for _ in range(4):
        L = tuple(rng.integers(0, 6, size=4)); val = rng.normal()
        for p in set(itertools.permutations(L)): T[p] += val          # sparse symmetric tensor
    x = s_in.I[:, 0] if s_in.I.shape[1] else None
    # random Cartan-component vector: apply a few random u(6) elements to the invariant
    xr = x.copy()
    for _ in range(3): xr = xr + s_in.op(rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6))) @ xr
    v0 = phi(s_in, xr); bt = baryon_terms(T); lhs = merge([])
    for c0 in range(0, len(bt), 96): lhs = lin((1, lhs), (1, apply_terms(v0, bt[c0:c0 + 96])))
    rhs = phi(s_out, model_baryon(k, T, xr, s_in, s_out))
    # best ratio lhs = kappa rhs
    kappa = inner(rhs, lhs) / inner(rhs, rhs); res = lin((1, lhs), (-kappa, rhs))
    rr = float(np.sqrt(np.real(inner(res, res)) / np.real(inner(lhs, lhs))))
    print("k", k, "->", k + 1, "kappa", np.round(kappa, 10), "relative residual", rr, flush=True)
    RES[f"{k}->{k+1}"] = {"kappa": [float(np.real(kappa)), float(np.imag(kappa))], "relative_residual": rr}
    json.dump(RES, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "baryon_test_result.json"), "w"), indent=1)
