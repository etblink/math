"""Exact checks for LIGHT_TYPES_2026_12_24.md. Integers only. Weights of so(9) are stored doubled.

1. S = irreducible Cl(16) module = 44 + 84 + 128.
2. S x R has a constituent with N = l2 + l3 >= 3 exactly when R is not (l,0,0,0); all R with first weight <= 4.
3. S x S contains 84 and 128; S x 84 and S x 128 contain the trivial type.
4. The invariants of the stabilizer in S x S x S: dimension to be compared with the rank 2066 of the module of singlet polynomials (RWE).
   5 splits it by type. Control: the opposite sign on the three half-turns must give another number.
"""
import itertools, sys
from collections import Counter
from fractions import Fraction

RHO = (7, 5, 3, 1)


def mul(a, b):
    c = Counter()
    for x, m in a.items():
        for y, n in b.items():
            c[tuple(p + q for p, q in zip(x, y))] += m * n
    return Counter({k: v for k, v in c.items() if v})


def s_character():
    # weights of S: the sixteen real fermions give eight modes with spinor weights (+,s2,s3,s4)/2, each contributing +-1/2 of it
    c = Counter({(0, 0, 0, 0): 1})
    for s in itertools.product((1, -1), repeat=3):
        w = (1,) + s   # doubled spinor weight; the mode contributes +-w/2, so keep everything times 4
        c = mul(c, Counter({w: 1, tuple(-x for x in w): 1}))
    assert all(x % 2 == 0 for k in c for x in k)
    return Counter({tuple(x // 2 for x in k): v for k, v in c.items()})


def denominator():
    c = Counter({RHO: 1})
    roots = []
    for i in range(4):
        roots.append(tuple(2 if k == i else 0 for k in range(4)))
        for j in range(i + 1, 4):
            for t in (1, -1):
                roots.append(tuple(2 if k == i else 2 * t if k == j else 0 for k in range(4)))
    for r in roots:
        d = Counter(c)
        for k, v in c.items():
            d[tuple(a - b for a, b in zip(k, r))] -= v
        c = Counter({k: v for k, v in d.items() if v})
    assert len(roots) == 16 and len(c) == 384
    return c


def dominant_chamber(w):
    """Sign and dominant representative of a strictly regular weight, or None."""
    a = [abs(x) for x in w]
    if 0 in a or len(set(a)) < 4:
        return None
    sign = (-1) ** sum(x < 0 for x in w)
    o = sorted(range(4), key=lambda i: -a[i])
    inv = sum(o[i] > o[j] for i in range(4) for j in range(i + 1, 4))
    return sign * (-1) ** inv, tuple(a[i] for i in o)


def tensor(weights, lam):
    """Klimyk: decompose (module with the given weights) x V_lam."""
    c = Counter()
    for w, m in weights.items():
        r = dominant_chamber(tuple(x + l + p for x, l, p in zip(w, lam, RHO)))
        if r:
            c[tuple(x - p for x, p in zip(r[1], RHO))] += r[0] * m
    c = Counter({k: v for k, v in c.items() if v})
    assert all(v > 0 for v in c.values())
    return c


def dim(lam):
    l = [x + p for x, p in zip(lam, RHO)]
    n, d = 1, 1
    for i in range(4):
        n *= l[i]; d *= RHO[i]
        for j in range(i + 1, 4):
            n *= l[i] ** 2 - l[j] ** 2; d *= RHO[i] ** 2 - RHO[j] ** 2
    q = Fraction(n, d)
    assert q.denominator == 1
    return int(q)


S = s_character()
assert sum(S.values()) == 256
dec = tensor(S, (0, 0, 0, 0))
print("1. S =", {k: dim(k) for k in dec})
assert sorted(dim(k) for k in dec) == [44, 84, 128]
R84, R128 = (2, 2, 2, 0), (3, 1, 1, 1)

N = lambda lam: Fraction(lam[1] + lam[2], 2)
n = 0
for lam in itertools.product(range(9), repeat=4):
    if all(lam[i] >= lam[i + 1] for i in range(3)) and len({x % 2 for x in lam}) == 1:
        c = tensor(S, lam)
        assert sum(m * dim(k) for k, m in c.items()) == 256 * dim(lam)
        assert (max(N(k) for k in c) >= 3) == (lam[1] + lam[2] > 0), lam
        n += 1
print("2. heavy constituent iff R is not (l,0,0,0): checked for", n, "types")
SS = Counter()
for k, m in dec.items():
    for j, v in tensor(S, k).items():
        SS[j] += m * v
print("3. in S x S: 84 occurs", SS[R84], "times, 128 occurs", SS[R128], "times; trivial type in S x 84, S x 128:", tensor(S, R84)[(0,) * 4], tensor(S, R128)[(0,) * 4])
assert SS[R84] and SS[R128] and tensor(S, R84)[(0,) * 4] == tensor(S, R128)[(0,) * 4] == 1

# 4. stabilizer: Spin(6) and half-turns in the planes of three principal axes. Rotation by pi in the plane of coordinate 1; Spin(6) has coordinates 2,3,4.
S3 = mul(mul(S, S), S)
den6 = Counter({(0, 0, 0): 1})
for i, j in ((0, 1), (0, 2), (1, 2)):
    for t in (1, -1):
        r = [0, 0, 0]; r[i] = 2; r[j] = 2 * t
        d = Counter(den6)
        for k, v in den6.items():
            d[tuple(a - b for a, b in zip(k, r))] -= v
        den6 = Counter({k: v for k, v in d.items() if v})


def invariants(turn):
    # sum over Spin(6) weights of the restricted character times the Weyl denominator prod(1 - e^-r): constant term
    c = [Counter(), Counter()]
    for (a, *b), m in S3.items():
        z = a % 4 if turn else 0      # e^{i pi a/2} = i^a
        for k, v in den6.items():
            if all(x + y == 0 for x, y in zip(b, k)):
                c[z % 2][0] += m * v * (-1 if z >= 2 else 1)
    assert c[1][0] == 0
    return c[0][0]


i0, i1 = invariants(False), invariants(True)
print("4. Spin(6) invariants", i0, " half-turn trace", i1, " stabilizer invariants", Fraction(i0 + 3 * i1, 4), " control with the opposite sign", Fraction(i0 - 3 * i1, 4), " mixed signs", Fraction(i0 - i1, 4))
assert Fraction(i0 + 3 * i1, 4) == 2066

# 5. the same count, split by the internal type R of the first factor
V9 = Counter({tuple(2 * t if k == i else 0 for k in range(4)): 1 for i in range(4) for t in (1, -1)}); V9[(0,) * 4] = 1
sq, cu = mul(V9, V9), mul(mul(V9, V9), V9)
dbl = Counter({tuple(2 * x for x in k): v for k, v in V9.items()}); tri = Counter({tuple(3 * x for x in k): v for k, v in V9.items()})
C44 = Counter({k: (sq[k] + dbl[k]) // 2 - (k == (0,) * 4) for k in sq}); mix = mul(V9, dbl)
C84 = Counter({k: (cu[k] - 3 * mix[k] + 2 * tri[k]) // 6 for k in cu})
C128 = Counter(S); C128.subtract(C44); C128.subtract(C84)
assert (sum(C44.values()), sum(C84.values()), sum(C128.values())) == (44, 84, 128) and min(C128.values()) >= 0
two, parts = mul(S, S), []
for c in (C44, C84, C128):
    S3 = mul(c, two)
    parts.append(Fraction(invariants(False) + 3 * invariants(True), 4))
print("5. split by R = 44, 84, 128:", [int(x) for x in parts], "sum", sum(parts))
assert sum(parts) == 2066 and all(x > 0 and x.denominator == 1 for x in parts)
print("ALL PASS")
