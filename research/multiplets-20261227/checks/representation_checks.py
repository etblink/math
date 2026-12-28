"""Exact character computations for Spin(9), integers only. Two questions.

A. Which types (k,0,0,0) occur in S x (l,0,0,0), S = 44 + 84 + 128?  (Racah-Speiser on the 256 weights of S.)
B. The angular multiplicity m_n of FIXED_DEGREE_COUNTING (branch research/triangular-structure-20261227): the multiplicity of the
   irreducible representation W_n = (n,0,0,0) in the gauge-invariant sections over the regular orbit of 9x3 matrices. By Frobenius
   reciprocity m_n = dim Hom_{M0}(W_n, F), where M0 is the lift of {(diag(e) + R6, diag(e)) : e signs, det e = 1, R6 in SO(6)} and
   F = S x S x S (one S for each colour) is the fermion space.
   On e = 1 the trace on F is chi_S(g)^3. On e != 1 the gauge part acts on two colours by the product of their 16 fermions, which is
   the parity of S up to a sign that occurs twice; so the trace is chi_S(g) str_S(g)^2.
   The full angular dimension is r_n = dim(W_n) m_n.
Control: with F replaced by the trivial representation, m_2 must be 3 (diagonal traceless symmetric matrices, one common entry on the
six unused axes) and m_1 must be 0."""
from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product

# ---------- weights of S, in units of 1/2 ----------
HALF = [w for w in product((1, -1), repeat=4) if w[0] == 1]          # the 16 of Spin(9), one of each pair, times 1/2
def spin_product(sign):
    """prod over the 8 pairs of (z^(w/2) + sign z^(-w/2)); exponents in units of 1/4, returned in units of 1/2."""
    p = {(0, 0, 0, 0): 1}
    for w in HALF:
        q = defaultdict(int)
        for e, c in p.items():
            q[tuple(a + b for a, b in zip(e, w))] += c
            q[tuple(a - b for a, b in zip(e, w))] += sign * c
        p = {e: c for e, c in q.items() if c}
    assert all(x % 2 == 0 for e in p for x in e)
    return {tuple(x // 2 for x in e): c for e, c in p.items()}
S, STR = spin_product(1), spin_product(-1)
assert sum(S.values()) == 256 and sum(STR.values()) == 0
even = {e: (S.get(e, 0) + STR.get(e, 0)) // 2 for e in S}
odd = {e: (S.get(e, 0) - STR.get(e, 0)) // 2 for e in S}
assert sorted((sum(even.values()), sum(odd.values()))) == [128, 128]
assert max(e for e, c in S.items() if c) == (4, 0, 0, 0), "highest weight (2,0,0,0) in half units"

# ---------- A: Racah-Speiser for B4 ----------
RHO = (7, 5, 3, 1)                                                     # rho in half units
def reflect(v):
    """Dominant representative of v (half units, already shifted by rho) and the sign, or None on a wall."""
    s = 1
    a = []
    for x in v:
        if x < 0: s = -s; x = -x
        a.append(x)
    if 0 in a or len(set(a)) < 4: return None
    s *= (-1) ** sum(a[i] < a[j] for i in range(4) for j in range(i + 1, 4))
    return tuple(sorted(a, reverse=True)), s
def tensor(mu):
    """S x mu, mu in half units: dictionary highest weight -> multiplicity."""
    out = defaultdict(int)
    for e, c in S.items():
        r = reflect(tuple(m + x + y for m, x, y in zip(mu, e, RHO)))
        if r: out[tuple(a - b for a, b in zip(r[0], RHO))] += r[1] * c
    out = {k: c for k, c in out.items() if c}
    assert all(c > 0 for c in out.values())
    return out
def dim(mu):
    """Weyl dimension formula, mu in half units."""
    v = [Fraction(m + r, 2) for m, r in zip(mu, RHO)]; r0 = [Fraction(r, 2) for r in RHO]
    d = Fraction(1)
    for i in range(4):
        d *= v[i] / r0[i]
        for j in range(i + 1, 4): d *= (v[i] ** 2 - v[j] ** 2) / (r0[i] ** 2 - r0[j] ** 2)
    assert d.denominator == 1
    return int(d)
assert [dim((2 * n, 0, 0, 0)) for n in (1, 2, 3)] == [9, 44, 156]
print("A. types (k,0,0,0) in S x (l,0,0,0), k with multiplicity:")
for l in range(9):
    t = tensor((2 * l, 0, 0, 0))
    assert sum(c * dim(k) for k, c in t.items()) == 256 * dim((2 * l, 0, 0, 0))
    ks = {k[0] // 2: c for k, c in sorted(t.items()) if k[1:] == (0, 0, 0)}
    assert all((k - l) % 2 == 0 for k in ks), "parity"
    assert l + 2 in ks
    print(f"   l={l}: {ks}   ({len(t)} types in all)")
print("   So S x (l,0,0,0) meets types (k,0,0,0) only with k = l mod 2, and always (l+2,0,0,0).")

# ---------- B: integration over the lift of M0 ----------
def mul(p, q):
    r = defaultdict(int)
    for a, x in p.items():
        for b, y in q.items(): r[tuple(i + j for i, j in zip(a, b))] += x * y
    return {k: c for k, c in r.items() if c}
def restrict(p, turned):
    """Set the first angle to 0 or to pi. exp(i pi k/2) = i^k for exponent k/2; result (real part, imaginary part)."""
    out = ({}, {})
    for e, c in p.items():
        k = (e[0] % 4) if turned else 0
        part, sgn = (k % 2, 1 if k < 2 else -1)
        out[part][e[1:]] = out[part].get(e[1:], 0) + sgn * c
    assert not {k: c for k, c in out[1].items() if c}, "traces are real"
    return {k: c for k, c in out[0].items() if c}
def vector_symmetric(n):
    """Character of (n,0,0,0) = Sym^n - Sym^(n-2) of the vector representation, half units."""
    ws = [(0, 0, 0, 0)] + [tuple(s * 2 * (i == j) for j in range(4)) for i in range(4) for s in (1, -1)]
    sym = [{(0, 0, 0, 0): 1}] + [{} for _ in range(n)]
    for w in ws:
        for k in range(1, n + 1):
            new = dict(sym[k])
            for e, c in sym[k - 1].items():
                f = tuple(a + b for a, b in zip(e, w)); new[f] = new.get(f, 0) + c
            sym[k] = new
    r = dict(sym[n])
    if n >= 2:
        for e, c in sym[n - 2].items(): r[e] = r.get(e, 0) - c
    r = {e: c for e, c in r.items() if c}
    assert sum(r.values()) == dim((2 * n, 0, 0, 0))
    return r
# Weyl integration for Spin(6) = D3: the constant term of f times prod_{positive roots} (1 - z^root)
D3 = {(0, 0, 0): 1}
for i in range(3):
    for j in range(i + 1, 3):
        for s in (1, -1):
            root = [0, 0, 0]; root[i] = 2; root[j] = 2 * s
            D3 = mul(D3, {(0, 0, 0): 1, tuple(root): -1})
def average(p, q):
    """Integral over Spin(6) of p q, both Weyl invariant."""
    qd = mul(q, D3) if len(q) < 4000 else None
    if qd is None: qd = mul(D3, q)
    return sum(c * qd.get(tuple(-x for x in e), 0) for e, c in p.items())
assert average({(0, 0, 0): 1}, {(0, 0, 0): 1}) == 1
S0, S1, T1 = restrict(S, False), restrict(S, True), restrict(STR, True)
F0, F1 = mul(mul(S0, S0), S0), mul(S1, mul(T1, T1))
assert sum(F0.values()) == 2 ** 24
def angular(n, f0, f1):
    w = vector_symmetric(n)
    total = Fraction(average(restrict(w, False), f0) + 3 * average(restrict(w, True), f1), 4)
    assert total.denominator == 1 and total >= 0, (n, total)
    return int(total)
one = {(0, 0, 0): 1}
control = [angular(n, one, one) for n in range(7)]
assert control[1] == 0 and control[2] == 3 and control[0] == 1
print("B. control, trivial fermion space, m_n for n = 0..6:", control)
from math import gamma, pi
I = gamma(.25) ** 3 * gamma(2.5) / (96 * gamma(3.25)); lead = 2 ** 1.5 * (4 * pi / 3) / (2 * pi) ** 3 * I
print("   n   dim W_n        m_n            r_n = dim W_n * m_n   coefficient of E^(9/4) (conditional on the draft)")
for n in range(0, 8):
    m = angular(n, F0, F1); d = dim((2 * n, 0, 0, 0))
    print(f"   {n}   {d:7d}   {m:8d}   {d * m:12d}" + (f"          {lead * d * m:.6g}" if n % 2 else "          (even: spectrum not discrete)"))
print("PASS")
