"""Howe-duality model of the Spin(6)-singlet sector (float; evidence C, validation stage).
(1) Adapted modes u_(A,rho,m) = e_m (x) v_(A,rho) on C^48 (colour-major x = 16c + b): v are J=+i,
    Spin(6)/Spin(3) torus weight vectors with v_(A,rho) = w_A v_(1,rho), w_A products of g_j g_k (j,k>=3),
    v_(A,-) = g0 g2 v_(A,+); colour e_0 = colour 0, e_{+-} = (colour1 +- i colour2)/sqrt2.
(2) For a Majorana bilinear Q = sum A_xy t_x t_y: f^dag_P f_Q coefficient h_PQ = 2 conj(u_P)^T (A - A^T) u_Q,
    pair coefficient 2 u_P^T A u_Q (antisymmetrised), constant 2 sum_P u_P^T A conj(u_P).
(3) Sector k model: Sym^4(Lambda^k C^6) with derivation action of h (6x6) and the U(6)-invariant inner
    product ||x^alpha||^2 = alpha!; I_k = SU(2)xSO(3) invariants in the Cartan component (max gl6 Casimir)."""
import sys, itertools, math, json, numpy as np, scipy.sparse as sp
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else '../o5_mass_native_check'); from ops import perm, sign
G = []
for i in range(9):
    g = np.zeros((16, 16))
    for b in range(16): g[b, perm[i][b]] = sign[i][b]
    G.append(g)
J = G[0] @ G[1] @ G[2]
T = [G[0] @ G[1] / 2, G[3] @ G[4] / 2, G[5] @ G[6] / 2, G[7] @ G[8] / 2]
def weight(v):
    out = []
    for M in [J] + T:
        Mv = M @ v; lam = (v.conj() @ Mv) / (v.conj() @ v)
        assert np.linalg.norm(Mv - lam * v) < 1e-9 * np.linalg.norm(v), "not an eigenvector"
        out.append(lam)
    assert abs(out[0] - 1j) < 1e-9
    return tuple(int(round(2 * (x / 1j).real)) for x in out[1:])
w_, V_ = np.linalg.eig(np.random.default_rng(5).normal(size=4) @ np.array(T) + 3.1 * J) if False else (None, None)
# start vector: joint eigenvector with weight (+1, -1,-1,-1)
rng = np.random.default_rng(11); H = sum(rng.normal() * t for t in T) + 3.1 * J
ev, EV = np.linalg.eig(H)
cands = [EV[:, k] for k in range(16) if abs(np.real(EV[:, k].conj() @ J @ EV[:, k] / (EV[:, k].conj() @ EV[:, k])) ) < 1e-6]
start = None
for v in [EV[:, k] for k in range(16)]:
    try:
        if weight(v) == (1, -1, -1, -1): start = v
    except AssertionError: pass
start = start / np.linalg.norm(start); j0 = int(np.argmax(np.abs(start))); start = start * abs(start[j0]) / start[j0]
# Weyl elements of Spin(6): products of g_j g_k with j,k >= 3
elems = [("1", np.eye(16))] + [(f"g{j}g{k}", G[j] @ G[k]) for j in range(3, 9) for k in range(j + 1, 9)]
vA = {}
for name, g in elems:
    v = g @ start
    try: wt = weight(v)
    except AssertionError: continue
    if wt[0] == 1 and wt[1:] not in vA: vA[wt[1:]] = (name, v)
assert len(vA) == 4, vA.keys()
Aw = sorted(vA, reverse=True)                     # A = 0..3
low = G[0] @ G[2]
spin = {}
for A, wt in enumerate(Aw):
    vp = vA[wt][1]; vm = low @ vp
    assert weight(vm) == (-1,) + wt
    spin[A, +1] = vp; spin[A, -1] = vm
col = {0: np.array([1, 0, 0], complex), 1: np.array([0, 1, 1j]) / np.sqrt(2), -1: np.array([0, 1, -1j]) / np.sqrt(2)}
Ecol = lambda a: (lambda e: (e.__setitem__(((a+1)%3,(a+2)%3), 1), e.__setitem__(((a+2)%3,(a+1)%3), -1), e)[2])(np.zeros((3, 3)))
for m, e in col.items(): assert np.allclose(Ecol(0) @ e, 1j * m * e)
ELL = [(r, m) for r in (1, -1) for m in (1, 0, -1)]   # l = 0..5
MODES = [(A, l) for A in range(4) for l in range(6)]
U = np.array([np.kron(col[ELL[l][1]], spin[A, ELL[l][0]]) for A, l in MODES]).T   # 48 x 24
assert np.allclose(U.conj().T @ U, np.eye(24)) and np.allclose(U.T @ U, 0)
def bilinear_h(Amat, name):
    h = 2 * U.conj().T @ (Amat - Amat.T) @ U
    pair = 2 * U.T @ Amat @ U; pair = pair - pair.T
    const = 2 * np.trace(U.T @ Amat @ U.conj())
    assert np.abs(pair).max() < 1e-9, (name, "pair terms")
    blocks = [h[6*A:6*A+6, 6*B:6*B+6] for A in range(4) for B in range(4)]
    h6 = h[:6, :6]
    for A in range(4):
        for B in range(4):
            blk = h[6*A:6*A+6, 6*B:6*B+6]
            assert np.abs(blk - (h6 if A == B else 0)).max() < 1e-9, (name, "flavour structure", A, B)
    return h6, const
def Kmat(a, i):
    Am = np.zeros((48, 48), complex)
    for b in range(16): Am[16*((a+1)%3) + b, 16*((a+2)%3) + perm[i][b]] = 1j * sign[i][b]
    return Am
hK, cK = {}, {}
for a in range(3):
    for i in range(3): hK[a, i], cK[a, i] = bilinear_h(Kmat(a, i), f"K{a}{i}")
def spin_gen(p, q):
    Am = np.zeros((48, 48), complex); g = G[p] @ G[q]
    for c in range(3): Am[16*c:16*c+16, 16*c:16*c+16] = g
    return Am
def col_gen(a):
    Am = np.zeros((48, 48), complex)
    for b in range(16): Am[16*((a+1)%3) + b, 16*((a+2)%3) + b] = 1
    return Am
hS = [bilinear_h(spin_gen(p, q), f"S{p}{q}")[0] for p, q in [(0, 1), (1, 2), (2, 0)]]
hC = [bilinear_h(col_gen(a), f"C{a}")[0] for a in range(3)]
info = {"spin6_weights_A": Aw, "weyl_elements": [vA[w][0] for w in Aw], "K_constants_max": float(max(abs(c) for c in cK.values())),
        "K_traceless": float(max(abs(np.trace(h)) for h in hK.values())), "K_hermitian": float(max(np.abs(h - h.conj().T).max() for h in hK.values()))}
# ---------- sector models ----------
def lam_basis(k): return list(itertools.combinations(range(6), k))
def lam_op(h, k):
    B = lam_basis(k); idx = {s: n for n, s in enumerate(B)}; M = np.zeros((len(B), len(B)), complex)
    for n, s in enumerate(B):
        for lp in s:
            sgn1 = (-1) ** sum(1 for t in s if t < lp); rest = [t for t in s if t != lp]
            for l in range(6):
                if abs(h[l, lp]) < 1e-14 or l in rest: continue
                sgn2 = (-1) ** sum(1 for t in rest if t < l)
                M[idx[tuple(sorted(rest + [l]))], n] += h[l, lp] * sgn1 * sgn2
    return M
class Sector:
    def __init__(s, k):
        s.k = k; s.L = len(lam_basis(k))
        s.basis = list(itertools.combinations_with_replacement(range(s.L), 4)); s.idx = {m: n for n, m in enumerate(s.basis)}
        s.w = np.array([math.prod(math.factorial(c) for c in np.unique(m, return_counts=True)[1]) for m in s.basis], float)
        s.cache = {}
    def op(s, h, key=None):
        if key is not None and key in s.cache: return s.cache[key]
        Lm = lam_op(h, s.k); rows, cols, vals = [], [], []
        for n, m in enumerate(s.basis):
            for j in range(4):
                col = Lm[:, m[j]]
                for t in np.nonzero(np.abs(col) > 1e-14)[0]:
                    mm = tuple(sorted(m[:j] + (int(t),) + m[j+1:])); rows.append(s.idx[mm]); cols.append(n); vals.append(col[t])
        M = sp.csr_matrix((vals, (rows, cols)), shape=(len(s.basis),) * 2)
        if key is not None: s.cache[key] = M
        return M
    def inner(s, u, v): return np.vdot(u * s.w, v) if False else np.sum(np.conj(u) * v * s.w)
def raising(gens):
    # find the torus element (diagonal in the l basis) and a raising operator in span(gens)
    Hd = [g for g in gens if np.abs(g - np.diag(np.diag(g))).max() < 1e-12]; assert len(Hd) == 1
    Hd = Hd[0]; others = [g for g in gens if g is not Hd]
    ad = np.array([[np.vdot(o2, Hd @ o1 - o1 @ Hd) / np.vdot(o2, o2) for o1 in others] for o2 in others])
    ev, vec = np.linalg.eig(ad); k = int(np.argmax(ev.imag if np.abs(ev.real).max() < 1e-9 else ev.real))
    R = sum(c * o for c, o in zip(vec[:, k], others))
    return Hd, R
HS, RS = raising(hS); HC, RC = raising(hC)
def build_sector(k):
    s = Sector(k)
    dS = np.real(np.diag(HS) / 1j) if np.abs(np.diag(HS).real).max() < 1e-12 else np.real(np.diag(HS))
    dC = np.real(np.diag(HC) / 1j) if np.abs(np.diag(HC).real).max() < 1e-12 else np.real(np.diag(HC))
    lamB = lam_basis(k); wS = np.array([sum(dS[l] for l in sub) for sub in lamB]); wC = np.array([sum(dC[l] for l in sub) for sub in lamB])
    zero = [n for n, m in enumerate(s.basis) if abs(sum(wS[j] for j in m)) < 1e-9 and abs(sum(wC[j] for j in m)) < 1e-9]
    RSo, RCo = s.op(RS), s.op(RC)
    Msub = sp.vstack([RSo[:, zero], RCo[:, zero]]).toarray()
    Wsq = np.sqrt(s.w[zero])
    # kernel in the weighted metric: x = D^{-1/2} y with y in kernel of M D^{-1/2}
    u_, sv, vh = np.linalg.svd(Msub / Wsq[None, :]) if Msub.shape[0] else (None, np.zeros(0), np.eye(len(zero)))
    rank = int(np.sum(sv > 1e-8 * max(1.0, sv.max() if len(sv) else 1.0)))
    ker = (vh[rank:].conj().T) / Wsq[:, None]            # columns: invariants (weighted-orthonormal)
    full = np.zeros((len(s.basis), ker.shape[1]), complex); full[zero] = ker
    # Casimir of gl6 on the invariants: C2 = sum_{l,l'} E_ll' E_l'l
    E = {(l, lp): s.op(np.eye(6)[:, [l]] @ np.eye(6)[[lp], :]) for l in range(6) for lp in range(6)}
    C2x = sum(E[l, lp] @ (E[lp, l] @ full) for l in range(6) for lp in range(6))
    Gm = np.array([[s.inner(full[:, p], full[:, q]) for q in range(full.shape[1])] for p in range(full.shape[1])])
    Cm = np.array([[s.inner(full[:, p], C2x[:, q]) for q in range(full.shape[1])] for p in range(full.shape[1])])
    ev, vec = np.linalg.eig(np.linalg.solve(Gm, Cm)) if full.shape[1] else (np.zeros(0), np.zeros((0, 0)))

    top = ev.real.max() if len(ev) else 0
    sel = [j for j in range(len(ev)) if abs(ev[j].real - top) < 1e-6]
    Ik = full @ vec[:, sel] if sel else np.zeros((len(s.basis), 0))
    # orthonormalise in weighted metric
    Gk = np.array([[s.inner(Ik[:, p], Ik[:, q]) for q in range(Ik.shape[1])] for p in range(Ik.shape[1])])
    if Ik.shape[1]: Ik = Ik @ np.linalg.inv(np.linalg.cholesky(Gk)).conj().T
    s.I = Ik; s.full_inv_dim = full.shape[1]; s.casimir_eigs = sorted(set(np.round(ev.real, 6)))
    return s
if __name__ == "__main__":
    sectors = [build_sector(k) for k in range(7)]
    info["sym4_dims"] = [len(s.basis) for s in sectors]
    info["invariants_in_Sym4"] = [s.full_inv_dim for s in sectors]
    info["casimir_eigs_on_invariants"] = [s.casimir_eigs for s in sectors]
    info["I_k_dims_cartan"] = [s.I.shape[1] for s in sectors]
    print(json.dumps(info, indent=1, default=str))
