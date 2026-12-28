"""Exact tests of the Mathematics Assistant's proposition (reviews/ASSISTANT_ISOLATING_EVEN_LABELS_2026_12_28.md):
for even l >= 2 and even k >= 0 the type (l,1,0,0) occurs in S x T_k once if k = l and not otherwise, and it comes from 84.
1. Multiplicities by Racah-Speiser, separately for 44, 84, 128: even l up to 60, even k up to 66. Control: odd k, where 44 contributes.
2. The witness tensor B of the proof, in exact Gaussian fractions: symmetric in the first l slots, total symmetrization zero, traceless,
   contraction (1 + 1/l) A(x,z,w) (x.z)^(l-1), for l = 2..5.
A test, not part of the proof. Uses the character code of representation_checks.py."""
import os
from itertools import combinations, combinations_with_replacement, product as iprod
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "representation_checks.py")).read()
exec(src[:src.index('print("A. types')])

add = lambda *v: tuple(map(sum, zip(*v)))
E = [tuple(2 * s if j == i else 0 for j in range(4)) for i in range(4) for s in (1, -1)] + [(0, 0, 0, 0)]      # weights of the vector, half units
W44, W84 = defaultdict(int), defaultdict(int)
for a, b in combinations_with_replacement(range(9), 2): W44[add(E[a], E[b])] += 1
W44[(0, 0, 0, 0)] -= 1
for a, b, c in combinations(range(9), 3): W84[add(E[a], E[b], E[c])] += 1
W128 = {k: c for k, c in ((k, S.get(k, 0) - W44.get(k, 0) - W84.get(k, 0)) for k in S) if c}
assert (sum(W44.values()), sum(W84.values()), sum(W128.values())) == (44, 84, 128) and all(c > 0 and k[0] % 2 for k, c in W128.items())
def mult(W, k, l):
    """Multiplicity of (l,1,0,0) in W x T_k."""
    t = 0
    for e, c in W.items():
        r = reflect(add((2 * k, 0, 0, 0), e, RHO))
        if r and tuple(a - b for a, b in zip(r[0], RHO)) == (2 * l, 2, 0, 0): t += r[1] * c
    return t
n = 0
for l in range(2, 61, 2):
    for k in range(0, 67, 2):
        assert [mult(W, k, l) for W in (W44, W84, W128)] == [0, int(k == l), 0], (l, k)
        n += 1
print("pairs of even degrees tested:", n)
assert [k for k in range(1, 12, 2) if mult(W44, k, 6)] == [5, 7]                                                  # control

Z = (Fraction(0), Fraction(0)); I1 = (Fraction(1), Fraction(0))
mul = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
plus = lambda a, b, s=1: (a[0] + s * b[0], a[1] + s * b[1])
x, z, w = [I1, (Fraction(0), Fraction(1)), Z], [I1, (Fraction(0), Fraction(-1)), Z], [Z, Z, I1]
SGN = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (0, 2, 1): -1, (2, 1, 0): -1, (1, 0, 2): -1}
def ten(vs, idx):
    p = I1
    for v, i in zip(vs, idx): p = mul(p, v[i])
    return p
for l in range(2, 6):
    B = {}
    for i in iprod(range(3), repeat=l + 1):
        v = ten([z] * l + [w], i)
        for p in range(l): v = plus(v, ten([w if q == p else z for q in range(l)] + [z], i), Fraction(-1, l))
        B[i] = v
    for i in B:
        assert all(B[i] == B[i[:p] + (i[p + 1], i[p]) + i[p + 2:]] for p in range(l - 1))
        t = Z
        for q in range(l + 1): t = plus(t, B[i[:q] + i[q + 1:] + (i[q],)])
        assert t == Z
    for r in iprod(range(3), repeat=l - 1):
        t1 = t2 = Z
        for i in range(3): t1, t2 = plus(t1, B[(i, i) + r]), plus(t2, B[(i,) + r + (i,)])
        assert t1 == t2 == Z
    val = A = Z
    for (a, b, c), s in SGN.items():
        A = plus(A, mul(mul(x[a], z[b]), w[c]), s)
        for r in iprod(range(3), repeat=l - 1): val = plus(val, mul(mul(x[a], B[(b,) + r + (c,)]), ten([x] * (l - 1), r)), s)
    assert val == tuple(Fraction(l + 1, l) * 2 ** (l - 1) * u for u in A) != Z
print("witness exact for l = 2, 3, 4, 5\nPASS")
