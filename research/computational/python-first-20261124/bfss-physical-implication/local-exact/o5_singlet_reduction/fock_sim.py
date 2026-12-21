"""Exact-structure float simulator of the adapted Fock space Lambda(C^24), modes P = 6A + l (flavour-major,
as MODES in howe_model.py), standard Jordan-Wigner order. Any Majorana bilinear sum A_xy t_x t_y is
converted with t_x = sum_p (b_px f_p + conj(b_px) f^dag_p), b = sqrt2 u, kept un-normal-ordered (exact).
Vectors are (masks int64 array, coeffs complex array). Phi' embeds the Sym^4(Lambda^k C^6) model:
Phi'(x1 x2 x3 x4) = (1/24) sum_{sigma in S4} f^dag_0(x_s0) f^dag_1(x_s1) f^dag_2(x_s2) f^dag_3(x_s3)|0>."""
import itertools, os, sys, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from howe_model import *          # U (48x24), MODES, hK, Kmat, spin_gen, col_gen, G, perm, sign, Sector, build_sector, lam_basis
BIT = np.int64(1)
def apply_ops(masks, coeffs, ops):
    """ops: list (dagger, P) applied right-to-left (ops[-1] first). Vectorised over states."""
    m = masks.copy(); c = coeffs.copy(); keep = np.ones(len(m), bool)
    for dag, P in reversed(ops):
        b = (m >> P) & 1
        ok = (b == 0) if dag else (b == 1)
        sgn = 1 - 2 * (np.bitwise_count(m & ((BIT << P) - 1)).astype(np.int64) & 1)
        keep &= ok; c = c * sgn; m = m ^ (BIT << P)
    return m[keep], c[keep]
def merge(parts, tol=1e-12):
    if not parts: return np.zeros(0, np.int64), np.zeros(0, complex)
    M = np.concatenate([p[0] for p in parts]); C = np.concatenate([p[1] for p in parts])
    if len(M) == 0: return M, C
    u, inv = np.unique(M, return_inverse=True); acc = np.zeros(len(u), complex); np.add.at(acc, inv, C)
    scale = max(1.0, np.abs(acc).max()); keep = np.abs(acc) > tol * scale
    return u[keep], acc[keep]
B_ = np.sqrt(2) * U                     # 48 x 24, columns b_p
def bilinear_terms(Am, tol=1e-12):
    terms = []
    for (s1, X1), (s2, X2) in itertools.product([(False, B_), (True, B_.conj())], repeat=2):
        Cm = X1.T @ Am @ X2               # [p,q] = sum_xy X1[x,p] A_xy X2[y,q]
        for p, q in zip(*np.nonzero(np.abs(Cm) > tol)):
            terms.append((Cm[p, q], [(s1, int(p)), (s2, int(q))]))
    return terms
def apply_terms(vec, terms):
    parts = []
    for c, ops in terms:
        m, cc = apply_ops(vec[0], vec[1], ops)
        if len(m): parts.append((m, c * cc))
    return merge(parts)
def inner(u, w):
    common, iu, iw = np.intersect1d(u[0], w[0], return_indices=True)
    return np.sum(np.conj(u[1][iu]) * w[1][iw])
def lin(*parts):
    ps = [(w[0], complex(c) * w[1]) for c, w in parts if c and len(w[0])]
    return merge(ps)
def phi(sector, x):
    """Phi' of a model vector x (array over sector.basis)."""
    lamB = lam_basis(sector.k); masks, coeffs = [], []
    for n in np.nonzero(np.abs(x) > 1e-14)[0]:
        mono = sector.basis[n]
        for sig in itertools.permutations(range(4)):
            ops = []
            for A in range(4):
                for l in lamB[mono[sig[A]]]: ops.append((True, 6 * A + l))
            m, c = apply_ops(np.array([0], np.int64), np.array([1 + 0j]), ops)
            if len(m): masks.append(m[0]); coeffs.append(c[0] * x[n] / 24)
    return merge([(np.array(masks, np.int64), np.array(coeffs, complex))])
def su4_raising_terms():
    out = []
    for A in range(4):
        for Bf in range(4):
            if A != Bf: out.append([(1.0, [(True, 6 * A + l), (False, 6 * Bf + l)]) for l in range(6)])
    return out
