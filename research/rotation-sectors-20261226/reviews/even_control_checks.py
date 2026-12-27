"""Exact checks (Gaussian integers, no floating point) for the completeness of V_m.
1. The commutators of the raising and lowering operators, from the repository's convention
   [J_ab, J_cd] = -i (d_bc J_ad - d_ac J_bd - d_bd J_ac + d_ad J_bc), in the vector representation.
2. Negative control: v = z x (z ^ e_0), z = e_8 + i e_7, has weight 2, is annihilated by all raising operators,
   is NOT annihilated by the transverse generators, and a relation of all quadratic functions does not kill it.
Independent of the assistant's own symbolic check; written from the statement only."""
from itertools import product
I = 1j                      # all entries are Gaussian integers of size < 2**50: exact in complex floats
R9 = range(9); d = lambda a, b: int(a == b)
# vector representation from HeavyRaise.Vector: J_ij e_k = i d_ki e_j - i d_kj e_i
def gen(i, j):
    return [[I*d(k, i)*d(r, j) - I*d(k, j)*d(r, i) for k in R9] for r in R9]
def mul(A, B): return [[sum(A[r][s]*B[s][k] for s in R9) for k in R9] for r in R9]
def lin(*t): return [[sum(c*A[r][k] for c, A in t) for k in R9] for r in R9]
J = {(a, b): gen(a, b) for a in R9 for b in R9}
def comm(A, B): return lin((1, mul(A, B)), (-1, mul(B, A)))
for a, b, c, e in product(R9, repeat=4):
    assert comm(J[a, b], J[c, e]) == lin((-I*d(b, c), J[a, e]), (I*d(a, c), J[b, e]), (I*d(b, e), J[a, c]), (-I*d(a, e), J[b, c]))
H = J[8, 7]; low = {k: lin((1, J[8, k]), (-I, J[7, k])) for k in range(7)}; up = {k: lin((1, J[8, k]), (I, J[7, k])) for k in range(7)}
zero = lin((0, H))
for j, k in product(range(7), repeat=2):
    assert comm(H, low[k]) == lin((-1, low[k])) and comm(low[j], low[k]) == zero
    assert comm(up[j], low[k]) == lin((2*d(j, k), H), (2*I, J[j, k]))
print("PASS commutators: [H,L]=-L, [L,L]=0, [R_j,L_k]=2 d_jk H + 2i J_jk")
# tensors of degree 3 as dictionaries
def act(A, t):
    out = {}
    for idx, c in t.items():
        for pos in range(3):
            for r in R9:
                x = A[r][idx[pos]]
                if x: key = idx[:pos] + (r,) + idx[pos+1:]; out[key] = out.get(key, 0) + x*c
    return {k: c for k, c in out.items() if c}
z = {8: 1, 7: I}; v = {}
for a, b in product(z, repeat=2):
    v[a, b, 0] = v.get((a, b, 0), 0) + z[a]*z[b]; v[a, 0, b] = v.get((a, 0, b), 0) - z[a]*z[b]
assert act(H, v) == {k: 2*c for k, c in v.items()}
assert all(act(up[k], v) == {} for k in range(7))
bad = [(i, j) for i, j in product(range(7), repeat=2) if act(J[i, j], v)]
assert bad
print("PASS control: weight 2 and all raising equations hold;", len(bad), "transverse generators do not annihilate v")
signs = [s for s in product((1, -1), repeat=9) if __import__("math").prod(s) == 1]
assert len(signs) == 256
def avg(idx): return sum(s[0]*s[7]*s[8]*__import__("math").prod(s[i] for i in idx) for s in signs)
assert all(avg((a, b)) == 0 for a, b in product(R9, repeat=2))
w = {k: c*avg(k)/256 for k, c in v.items() if avg(k)}
assert w
print("PASS relation: kills all 81 quadratic monomials, keeps", len(w), "of", len(v), "components of v")
print("So the transverse equations cannot be dropped from the target.")
