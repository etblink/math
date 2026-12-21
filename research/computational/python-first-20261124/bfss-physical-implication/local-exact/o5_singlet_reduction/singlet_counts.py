"""Exact invariant counts in the 48-Majorana Fock space F = spinor of so(48) restricted to
Spin(9) x SO(3)_color (evidence C, exact integer arithmetic; Brauer-Klimyk / Weyl multiplicity formula
mult_0 = sum_{w in W} sgn(w) m(w rho - rho) applied to the torus character).
Torus of Spin(9): planes (0,1),(3,4),(5,6),(7,8) (axis 2 fixed), coordinates e1 (Spin(3) plane on axes 0..2)
and e2,e3,e4 (Spin(6) on axes 3..8); color SO(3) coordinate e5. Weights of the 16: (+-1/2)^4 in (e1..e4),
of the color 3: {-1,0,1} e5. F character = prod over 24 pairs (x^{w/2} + x^{-w/2}). Coordinates are
stored scaled by 4 (integers). Also: Schur-function counts of the SU(4)-invariant summands S_(4^k)C^6
and the K4 x SO(6) count of arXiv:2611.09837 Appendix D."""
import itertools, json
from collections import defaultdict
from fractions import Fraction
spin = [s for s in itertools.product((1, -1), repeat=4) if s[0] == 1]          # 8 weights with e1 = +1/2
W24 = [tuple(2 * x for x in s) + (4 * c,) for s in spin for c in (-1, 0, 1)]   # w scaled by 4: (2s, 4c)
half = [tuple(x // 2 for x in w) for w in W24]                                   # w/2 scaled by 4
ch = {(0, 0, 0, 0, 0): 1}
for h in half:
    n = defaultdict(int)
    for mu, m in ch.items():
        n[tuple(a + b for a, b in zip(mu, h))] += m; n[tuple(a - b for a, b in zip(mu, h))] += m
    ch = dict(n)
assert sum(ch.values()) == 2**24
def inv_count(char, coords, weyl):
    """Sum over weyl elements (functions on the coordinate tuple restricted to `coords`) of sgn * m(w rho - rho),
    after marginalising the other coordinates."""
    marg = defaultdict(int)
    for mu, m in char.items(): marg[tuple(mu[c] for c in coords)] += m
    tot = 0
    for sg, wr in weyl: tot += sg * marg.get(wr, 0)
    return tot
def perm_sign(p):
    s, p = 1, list(p)
    for i in range(len(p)):
        while p[i] != i: j = p[i]; p[i], p[j] = p[j], p[i]; s = -s
    return s
def weyl_B(rho):   # signed permutations; rho scaled by 4
    n = len(rho); out = []
    for p in itertools.permutations(range(n)):
        for sg in itertools.product((1, -1), repeat=n):
            wr = tuple(sg[k] * rho[p[k]] - rho[k] for k in range(n))
            out.append((perm_sign(p) * (1 if sg.count(-1) % 2 == 0 else -1), wr))
    return out
def weyl_D(rho):   # permutations with even sign changes; sgn = sign of permutation
    n = len(rho); out = []
    for p in itertools.permutations(range(n)):
        for sg in itertools.product((1, -1), repeat=n):
            if sg.count(-1) % 2: continue
            out.append((perm_sign(p), tuple(sg[k] * rho[p[k]] - rho[k] for k in range(n))))
    return out
def prod_weyl(*ws):
    out = [(1, ())]
    for w in ws: out = [(s1 * s2, r1 + r2) for s1, r1 in out for s2, r2 in w]
    return out
A1 = lambda r: [(1, (0,)), (-1, (-2 * r,))]          # rho scaled; reflection rho -> -rho
rB4 = (14, 10, 6, 2); rD3 = (8, 4, 0); rB1 = 2; rcol = 2   # 4*rho: B4 (7/2,5/2,3/2,1/2), D3 (2,1,0), so(3) 1/2
res = {}
res["spin6_singlets"] = inv_count(ch, (1, 2, 3), weyl_D(rD3))
res["spin6_x_color_singlets"] = inv_count(ch, (1, 2, 3, 4), prod_weyl(weyl_D(rD3), A1(rcol)))
res["spin6_x_color_x_spin3_singlets"] = inv_count(ch, (0, 1, 2, 3, 4), prod_weyl(A1(rB1), weyl_D(rD3), A1(rcol)))
res["spin9_singlets"] = inv_count(ch, (0, 1, 2, 3), weyl_B(rB4))
res["spin9_x_color_singlets"] = inv_count(ch, (0, 1, 2, 3, 4), prod_weyl(weyl_B(rB4), A1(rcol)))
res["color_singlets"] = inv_count(ch, (4,), A1(rcol))
# Schur functions s_(4^k) of GL6 (dimension) and the K4 count of 2611.09837 App. D
def schur_dim(lam, n):
    lam = list(lam) + [0] * (n - len(lam)); num = den = 1
    for i in range(n):
        for j in range(i + 1, n): num *= (lam[i] - lam[j] + j - i); den *= (j - i)
    return num // den
dims = [schur_dim([4] * k, 6) for k in range(7)]
res["dim_S_(4^k)C6"] = dims; res["sum_dim_S_(4^k)C6"] = sum(dims)
# Gaussian-integer arithmetic for the twisted Schur values (dual Jacobi-Trudi: s_(4^k) = det(e_{k-i+j}), 4x4)
def gmul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def gadd(a, b): return (a[0] + b[0], a[1] + b[1])
def esym(vals):
    e = [(1, 0)] + [(0, 0)] * len(vals)
    for v in vals:
        for m in range(len(vals), 0, -1): e[m] = gadd(e[m], gmul(e[m - 1], v))
    return e
def gdet(Mx):
    n = len(Mx)
    if n == 1: return Mx[0][0]
    tot = (0, 0)
    for j in range(n):
        minor = [row[:j] + row[j + 1:] for row in Mx[1:]]
        t = gmul(Mx[0][j], gdet(minor)); tot = gadd(tot, t if j % 2 == 0 else (-t[0], -t[1]))
    return tot
def schur_rect(k, vals):
    e = esym(vals); E = lambda m: e[m] if 0 <= m <= len(vals) else (0, 0)
    return gdet([[E(k - i + j) for j in range(4)] for i in range(4)])
twist = [(0, 1)] * 3 + [(0, -1)] * 3
assert all(schur_rect(k, [(1, 0)] * 6) == (dims[k], 0) for k in range(7))
tw = [schur_rect(k, twist) for k in range(7)]
assert all(t[1] == 0 for t in tw)
mk = [Fraction(dims[k] + 3 * tw[k][0], 4) for k in range(7)]
assert all(m.denominator == 1 for m in mk)
res["K4_twisted_schur_values"] = [t[0] for t in tw]
res["K4_counts_m_k"] = [int(m) for m in mk]; res["K4_total"] = int(sum(mk))
print(json.dumps(res, indent=1)); json.dump(res, open("singlet_counts_result.json", "w"), indent=1)
