"""Exact Lie-algebra structure of the native K operators (evidence C, exact integer/rational arithmetic).
Native K_{a,i} = I sum_b gamma_i[b,perm_i b] t^{a+1}_b t^{a+2}_{perm_i b} (ops.py) corresponds to the
antisymmetric 48x48 matrix M_{a,i} = E_a (x) gamma_i on R^3_color (x) R^16_spin (bilinear <-> so(48),
brackets <-> commutators up to a fixed factor). Reports dimensions, rank, Killing nondegeneracy, the
commutant in gl(48,R), and the action on the Spin(6)-adapted complex polarization."""
import sys, json, itertools, numpy as np
from fractions import Fraction
sys.path.insert(0, sys.argv[1]); from ops import perm, sign
def gam(i):
    g = np.zeros((16, 16), dtype=np.int64)
    for b in range(16): g[b, perm[i][b]] = sign[i][b]
    return g
G = [gam(i) for i in range(9)]
I16 = np.eye(16, dtype=np.int64)
cl = all(((G[i] @ G[j] + G[j] @ G[i]) == (2 * I16 if i == j else 0)).all() for i in range(9) for j in range(9))
sym = all((g == g.T).all() for g in G)
def E(a):  # color so(3) generator coupling colors a+1, a+2
    e = np.zeros((3, 3), dtype=np.int64); e[(a + 1) % 3, (a + 2) % 3] = 1; e[(a + 2) % 3, (a + 1) % 3] = -1; return e
def M(a, i): return np.kron(E(a), G[i])
P = 2**61 - 1
def rank_modp(rows):
    A = [list(map(int, r)) for r in rows]; r = 0; ncol = len(A[0]) if A else 0
    for c in range(ncol):
        piv = next((k for k in range(r, len(A)) if A[k][c] % P), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]; inv = pow(A[r][c] % P, P - 2, P)
        A[r] = [x * inv % P for x in A[r]]
        for k in range(len(A)):
            if k != r and A[k][c] % P:
                f = A[k][c]; A[k] = [(x - f * y) % P for x, y in zip(A[k], A[r])]
        r += 1
    return r
def generate(gens):
    basis = []; 
    def add(m):
        if rank_modp([b.ravel() for b in basis] + [m.ravel()]) > len(basis): basis.append(m); return True
        return False
    for g in gens: add(g)
    changed = True
    while changed:
        changed = False
        for x, y in itertools.combinations(list(basis), 2):
            if add(x @ y - y @ x): changed = True
    return basis
out = {"gamma_clifford": cl, "gamma_symmetric": sym}
diag = generate([M(a, a) for a in range(3)]); act = generate([M(a, i) for a in range(3) for i in range(3)])
out["dim_diag_algebra"] = len(diag); out["dim_active_algebra"] = len(act)
out["diag_commute"] = [bool(((M(a, a) @ M(b, b) - M(b, b) @ M(a, a)) == 0).all()) for a, b in [(0, 1), (0, 2), (1, 2)]]
def struct(basis):
    rng = np.random.default_rng(7); B = np.array([b.ravel() for b in basis], float)
    coords = lambda m: np.linalg.lstsq(B.T, m.ravel().astype(float), rcond=None)[0]
    ad = lambda x: np.array([coords(x @ b - b @ x) for b in basis]).T
    x = sum(rng.normal() * b for b in basis); rk = len(basis) - np.linalg.matrix_rank(ad(x), tol=1e-8)
    kil = np.array([[np.trace(ad(a) @ ad(b)) for b in basis] for a in basis])
    ev = np.linalg.eigvalsh((kil + kil.T) / 2)
    # commutant in gl(48): solve X b = b X for all b
    n = basis[0].shape[0]; rows = [np.kron(b, np.eye(n)) - np.kron(np.eye(n), b.T) for b in basis]
    comm = n * n - np.linalg.matrix_rank(np.vstack(rows).astype(float), tol=1e-8)
    return {"rank": int(rk), "killing_nondegenerate": bool(np.abs(ev).min() > 1e-8), "killing_negative_definite": bool(ev.max() < -1e-8), "commutant_dim_gl48": int(comm)}
out["diag_structure"] = struct(diag); out["active_structure"] = struct(act)
# Spin(6) = so(6) on spatial axes 3..8, color-diagonal; complex structure J = 1 (x) gamma0 gamma1 gamma2
spin6 = [np.kron(np.eye(3, dtype=np.int64), G[j] @ G[k]) for j in range(3, 9) for k in range(j + 1, 9)]
J = np.kron(np.eye(3, dtype=np.int64), G[0] @ G[1] @ G[2])
out["J_squared_minus_one"] = bool((J @ J == -np.eye(48, dtype=np.int64)).all())
out["active_commutes_with_spin6"] = all(((m @ s - s @ m) == 0).all() for m in act for s in spin6)
out["active_commutes_with_J"] = all(((m @ J - J @ m) == 0).all() for m in act)
out["spin6_commutes_with_J"] = all(((s @ J - J @ s) == 0).all() for s in spin6)
# restrict to the +i eigenspace of J (complex dim 24 = C^4 (x) C^6) and test su(6) (x) 1_4 structure:
w, V = np.linalg.eig(J.astype(complex)); Vp = V[:, np.abs(w - 1j) < 1e-8]; Q, _ = np.linalg.qr(Vp)
res = lambda m: Q.conj().T @ m.astype(complex) @ Q
A = [res(m) for m in act]; S6 = [res(s) for s in spin6]
# the commutant of the Spin(6) image in gl(24,C) should be gl(6,C) (x) 1; active image should be all of su(6) there
rowsC = [np.kron(s, np.eye(24)) - np.kron(np.eye(24), s.T) for s in S6]
out["spin6_commutant_complex_dim"] = int(576 - np.linalg.matrix_rank(np.vstack(rowsC), tol=1e-8))
out["active_traceless_on_C24"] = bool(max(abs(np.trace(a)) for a in A) < 1e-9)
out["active_real_span_dim_on_C24"] = int(np.linalg.matrix_rank(np.array([np.concatenate([a.ravel().real, a.ravel().imag]) for a in A]), tol=1e-8))
print(json.dumps(out, indent=1))
json.dump(out, open("lie_algebras_result.json", "w"), indent=1)
