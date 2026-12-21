"""Joint weights of the Spin(3) x Spin(6) x SO(3)_color torus and of J = 1 (x) g0 g1 g2 on C^48 (numerical
diagonalisation of commuting integer matrices, weights rounded and asserted integral), then exact
invariant counts per adapted fermion number n = 4k (evidence C). Also the branching of the
adapted C^6 under the diagonal su(3) (complex commutant dimension on C^24)."""
import sys, json, itertools, numpy as np
from collections import defaultdict
sys.path.insert(0, sys.argv[1]); from ops import perm, sign
G = []
for i in range(9):
    g = np.zeros((16, 16)); 
    for b in range(16): g[b, perm[i][b]] = sign[i][b]
    G.append(g)
E = lambda a: (lambda e: (e.__setitem__(((a+1)%3,(a+2)%3), 1), e.__setitem__(((a+2)%3,(a+1)%3), -1), e)[2])(np.zeros((3, 3)))
I3, I16 = np.eye(3), np.eye(16)
# torus generators (antisymmetric, eigenvalues i*weight); spin rotation in plane (p,q) acts on spinors by g_p g_q / 2
T = [np.kron(I3, G[0] @ G[1] / 2), np.kron(I3, G[3] @ G[4] / 2), np.kron(I3, G[5] @ G[6] / 2), np.kron(I3, G[7] @ G[8] / 2), np.kron(E(0), I16)]
J = np.kron(I3, G[0] @ G[1] @ G[2])
rng = np.random.default_rng(3); c = rng.normal(size=6)
H = sum(ci * t for ci, t in zip(c, T + [J]))
w, V = np.linalg.eig(H)
weights = []
for k in range(48):
    v = V[:, k]; wt = [ (v.conj() @ (t @ v)) / (v.conj() @ v) / 1j for t in T + [J]]
    wt = [complex(x) for x in wt]; assert all(abs(x.imag) < 1e-8 for x in wt)
    weights.append(tuple(round(2 * x.real) for x in wt))     # scaled by 2: spin coords +-1, color +-2/0, J +-2

plus = [w_[:5] for w_ in weights if w_[5] == 2]; assert len(plus) == 24
# t-graded Fock character in scaled-by-2 weights (x^{-w/2} + t x^{w/2}) -> store doubled exponents (scale 4)
ch = {(0,) * 5 + (0,): 1}
for wv in plus:
    n = defaultdict(int)
    for mu, m in ch.items():
        n[tuple(a - b for a, b in zip(mu[:5], wv)) + (mu[5],)] += m
        n[tuple(a + b for a, b in zip(mu[:5], wv)) + (mu[5] + 1,)] += m
    ch = dict(n)
assert sum(ch.values()) == 2**24
def perm_sign(p):
    s, p = 1, list(p)
    for i in range(len(p)):
        while p[i] != i: j = p[i]; p[i], p[j] = p[j], p[i]; s = -s
    return s
def weyl_D3(rho):
    out = []
    for p in itertools.permutations(range(3)):
        for sg in itertools.product((1, -1), repeat=3):
            if sg.count(-1) % 2 == 0: out.append((perm_sign(p), tuple(sg[k] * rho[p[k]] - rho[k] for k in range(3))))
    return out
A1 = lambda r: [(1, (0,)), (-1, (-2 * r,))]
def prod(*ws):
    out = [(1, ())]
    for w_ in ws: out = [(a * b, r + s) for a, r in out for b, s in w_]
    return out
# exponents of x^{+-w/2} are stored at scale 4 (spin +-1/4 -> +-1, colour +-1/2 -> +-2)
rD3, rB1, rcol = (8, 4, 0), 2, 2   # rho scaled by 4 (exponents are w/2 at scale 4)
def count(coords, weyl):
    per = defaultdict(lambda: defaultdict(int))
    for mu, m in ch.items(): per[mu[5]][tuple(mu[c] for c in coords)] += m
    return {n: sum(s * per[n].get(r, 0) for s, r in weyl) for n in sorted(per)}
res = {"J_plus_weights(spin3,spin6x3,color; scaled x2)": sorted(plus)}
s6 = count((1, 2, 3), weyl_D3(rD3)); res["spin6_singlets_by_n"] = {n: v for n, v in s6.items() if v}
s6c = count((1, 2, 3, 4), prod(weyl_D3(rD3), A1(rcol))); res["spin6_color_by_n"] = {n: v for n, v in s6c.items() if v}
s6c3 = count((0, 1, 2, 3, 4), prod(A1(rB1), weyl_D3(rD3), A1(rcol))); res["spin6_color_spin3_by_n"] = {n: v for n, v in s6c3.items() if v}
# diagonal su(3) branching on adapted C^24
def M(a, i): return np.kron(E(a), G[i])
wJ, VJ = np.linalg.eig(J.astype(complex)); Q, _ = np.linalg.qr(VJ[:, np.abs(wJ - 1j) < 1e-8])
D = [Q.conj().T @ M(a, a) @ Q for a in range(3)]
rows = [np.kron(d, np.eye(24)) - np.kron(np.eye(24), d.T) for d in D]
res["diag_su3_complex_commutant_on_C24"] = int(576 - np.linalg.matrix_rank(np.vstack(rows), tol=1e-8))
A = [Q.conj().T @ M(a, i) @ Q for a in range(3) for i in range(3)]
rows = [np.kron(d, np.eye(24)) - np.kron(np.eye(24), d.T) for d in A]
res["active_su6_complex_commutant_on_C24"] = int(576 - np.linalg.matrix_rank(np.vstack(rows), tol=1e-8))
print(json.dumps(res, indent=1, default=str)); json.dump(res, open("graded_counts_result.json", "w"), indent=1, default=str)
