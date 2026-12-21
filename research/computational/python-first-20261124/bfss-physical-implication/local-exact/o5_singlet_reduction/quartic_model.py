"""Model (Sym^4(Lambda^k C^6), k = 0..6) operator for the transverse quartic Q_bc = sum_{j>=3} K_bj K_cj, from its exact
normal-ordered decomposition (transverse_quartic.py), and validation against the Fock action on the bound seed:
Phi'(Q_model S~) vs Q_fock Phi'(S~) (float)."""
import os, sys, itertools, json, numpy as np; sys.argv = ['x', '../o5_mass_native_check']; here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import scipy.sparse as sp
from fock_sim import *
import transverse_quartic as tq
sectors = [build_sector(k) for k in range(7)]
wedge = lambda l, sub: None if l in sub else ((-1) ** sum(1 for t in sub if t < l), tuple(sorted(sub + (l,))))
def creation_map(cdict, k):
    """model map Sym^4(Lambda^k) -> Sym^4(Lambda^{k+1}) for sum_{l0..l3} c_l f^dag_{0 l0} f^dag_{1 l1} f^dag_{2 l2} f^dag_{3 l3}:
    x1 x2 x3 x4 -> sum_l c_l sum over assignments of (l0..l3) to the four slots prod (l ^ x) (c symmetric)."""
    s_in, s_out = sectors[k], sectors[k + 1]; LB_in = lam_basis(k); idx_out = {sb: n for n, sb in enumerate(lam_basis(k + 1))}
    rows, cols, vals = [], [], []
    for n, mono in enumerate(s_in.basis):
        for l, c in cdict.items():
            v = c; parts = []
            for j in range(4):
                w = wedge(l[j], LB_in[mono[j]])
                if w is None: v = 0; break
                v *= w[0]; parts.append(idx_out[w[1]])
            if v: rows.append(s_out.idx[tuple(sorted(parts))]); cols.append(n); vals.append(v)
    return sp.csr_matrix((vals, (rows, cols)), shape=(len(s_out.basis), len(s_in.basis)))
def wadj(M, s_from, s_to):
    """weighted adjoint of M: s_from -> s_to, w.r.t. the alpha! metrics: W_from^{-1} M^H W_to."""
    return sp.diags(1 / s_from.w) @ M.conj().T @ sp.diags(s_to.w)
def model_Q(Q):
    cls = tq.classify(Q)
    # creation f^dag^4: coefficient by flavour-ordered mode tuple
    cre = {}
    for m, v in cls.get((True, True, True, True), {}).items():
        Ps = [P for _, P in m]; assert [P // 6 for P in Ps] == [0, 1, 2, 3]; cre[tuple(P % 6 for P in Ps)] = v
    # symmetry of c in l (SU(4) invariance) check
    sym_dev = max((abs(cre.get(tuple(p[i] for i in perm_), 0) - v) for p, v in cre.items() for perm_ in itertools.permutations(range(4))), default=0)
    ann = {}
    for m, v in cls.get((False, False, False, False), {}).items():
        Ps = [P for _, P in m]; assert [P // 6 for P in Ps] == [0, 1, 2, 3]; ann[tuple(P % 6 for P in Ps)] = np.conj(v)
    # mixed f^dag f^dag f f -> antisymmetrised C, w1(l1 l2 l3 l4) = C((0,l1),(1,l2),(1,l3),(0,l4))
    C = {}
    for m, v in cls.get((True, True, False, False), {}).items():
        (_, P1), (_, P2), (_, P3), (_, P4) = m
        for (a, b, s1) in [(P1, P2, 1), (P2, P1, -1)]:
            for (c, d, s2) in [(P3, P4, 1), (P4, P3, -1)]: C[a, b, c, d] = C.get((a, b, c, d), 0) + v * s1 * s2 / 4
    w1 = np.zeros((6,) * 4, complex)
    for l in itertools.product(range(6), repeat=4): w1[l] = C.get((l[0], 6 + l[1], 6 + l[2], l[3]), 0)
    # consistency: same w1 for every ordered flavour pair, and A = B terms = w1 + w2 with w2(l1l2l3l4) = -w1(l1l2l4l3)
    dev = 0.0
    for A, B in itertools.permutations(range(4), 2):
        for l in itertools.product(range(6), repeat=4):
            dev = max(dev, abs(C.get((6*A + l[0], 6*B + l[1], 6*B + l[2], 6*A + l[3]), 0) - w1[l]))
    for A in range(4):
        for l in itertools.product(range(6), repeat=4):
            dev = max(dev, abs(C.get((6*A + l[0], 6*A + l[1], 6*A + l[2], 6*A + l[3]), 0) - (w1[l] - w1[l[0], l[1], l[3], l[2]])))
    h = np.zeros((24, 24), complex)
    for m, v in cls.get((True, False), {}).items(): h[m[0][1], m[1][1]] += v
    h6 = h[:6, :6]; hdev = max(abs(h[6*A:6*A+6, 6*B:6*B+6] - (h6 if A == B else 0)).max() for A in range(4) for B in range(4))
    const = Q.get((), 0)
    ops = []
    for k in range(7):
        s = sectors[k]; Ek = {(a, b): s.op(np.eye(6)[:, [a]] @ np.eye(6)[[b], :], ("E", a, b)) for a in range(6) for b in range(6)}
        M = sp.identity(len(s.basis), format='csr') * const + s.op(h6)
        Mix = None
        for l in zip(*np.nonzero(np.abs(w1) > 1e-12)):
            l1, l2, l3, l4 = l; term = 2 * w1[l] * (Ek[l1, l4] @ Ek[l2, l3] - (Ek[l1, l3] if l2 == l4 else 0))
            Mix = term if Mix is None else Mix + term
        if Mix is not None: M = M + Mix
        ops.append(M)
    up = [creation_map(cre, k) for k in range(6)]
    down = [wadj(creation_map(ann, k), sectors[k], sectors[k + 1]) for k in range(6)] if ann else None
    def apply(x):
        y = [ops[k] @ x[k] for k in range(7)]
        for k in range(6):
            y[k + 1] = y[k + 1] + up[k] @ x[k]
            if down: y[k] = y[k] + down[k] @ x[k + 1]
        return y
    return apply, {"creation_symmetry_dev": float(sym_dev), "mixed_su4_dev": float(dev), "bilinear_flavour_dev": float(hdev), "constant": complex(const)}
if __name__ == "__main__":
    b = json.load(open(os.path.join(here, "bind_seed_result.json")))["coefficients"]
    Sm = [sectors[k].I @ np.array([complex(*b[f"{k},{p}"]) for p in range(sectors[k].I.shape[1])]) if sectors[k].I.shape[1] else np.zeros(len(sectors[k].basis), complex) for k in range(7)]
    Sf = merge([phi(sectors[k], Sm[k]) for k in range(7)])
    print("seed norm (Fock):", np.real(inner(Sf, Sf)))
    out = {}
    for (bb, cc) in [(0, 0), (0, 1), (1, 1), (1, 2)]:
        Q = {}
        for j in range(3, 9):
            for m, v in tq.mul(tq.Kt[bb, j], tq.Kt[cc, j]).items(): Q[m] = Q.get(m, 0) + v
        sc = max(abs(v) for v in Q.values()); Q = {m: v for m, v in Q.items() if abs(v) > 1e-9 * sc}   # drop float cancellation noise
        apply, chk = model_Q(Q)
        ym = apply(Sm); lhs = merge([phi(sectors[k], ym[k]) for k in range(7)])
        rhs = merge([])
        for j in range(3, 9):
            rhs = lin((1, rhs), (1, apply_terms(apply_terms(Sf, bilinear_terms(Kmat(cc, j))), bilinear_terms(Kmat(bb, j)))))
        r = lin((1, lhs), (-1, rhs)); rel = float(np.sqrt(np.real(inner(r, r)) / np.real(inner(rhs, rhs))))
        out[f"Q{bb}{cc}"] = dict(chk, rel_residual_vs_fock=rel); print(f"Q{bb}{cc}", out[f"Q{bb}{cc}"], flush=True)
    json.dump(out, open(os.path.join(here, "quartic_model_result.json"), "w"), indent=1, default=str)
