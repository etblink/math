"""Bounded exact exploration (FIXED52 W2, owner refinement 3). Not a proof.

Question: can the Gaussian moment work for the scalar margin be compressed to one universal
moment table of a standard 3x3 Wishart Gram matrix, instead of thousands of certificates?

G = sum_{r=1}^{9} x_r x_r^T with x_r ~ N(0, I/2) in R^3 (the normalization of normalMoment,
weight exp(-y.y)). Entries indexed (p,q), p<=q, in order 00,11,22,01,02,12.

(1) Gram-level Stein recursion, derived from the Lean-proved coordinate identity
    E[x f] = 1/2 E[f'] (BFSSFixed52Stein.stein / CovarianceMoments.covariance_recursion):
      E[G_ac f] = 9/2 delta_ac E[f] + 1/2 sum_{p<=q} E[ df/dG_pq (delta_pa G_cq + delta_qa G_cp) ].
(2) Independent determinant MGF: E exp(tr(T G)) = det(I - T)^(-9/2), T_pp = t_pp,
    T_pq = T_qp = t_pq / 2, so E[prod G^e] = prod(e!) [t^e] det(I - T)^(-9/2).
(3) Diagonal scaling G = L^{1/2} G0 L^{1/2}: monomial prod G_pq^e scales by
    prod_p lambda_p^{m_p / 2}, m_p = 2 e_pp + sum_{q != p} e_pq. Check m_p is even whenever
    the universal moment is nonzero, so no square roots of eigenvalues appear.

Usage: python3 -I explore_wishart_compression.py DEGREE OUT.json
"""
import json
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial

PAIRS = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
IDX = {p: i for i, p in enumerate(PAIRS)}


def ent(a, b):
    return IDX[(min(a, b), max(a, b))]


def monomials(deg):
    out = []
    for e in product(range(deg + 1), repeat=6):
        if sum(e) <= deg:
            out.append(e)
    return out


ROWS = F(9, 2)      # n/2 for n = 9 rows; negative controls perturb these two constants
HALF = F(1, 2)


@lru_cache(maxsize=None)
def stein(e):
    """E[prod G^e] by the Gram-level Stein recursion."""
    if sum(e) == 0:
        return F(1)
    k = next(i for i, x in enumerate(e) if x)
    a, c = PAIRS[k]
    f = list(e)
    f[k] -= 1
    f = tuple(f)
    total = F(0)
    if a == c:
        total += ROWS * stein(f)
    # 1/2 sum_{p<=q} E[ df/dG_pq * (delta_pa G_cq + delta_qa G_cp) ]
    for j, (p, q) in enumerate(PAIRS):
        if f[j] == 0:
            continue
        for (pp, other) in ((p, q), (q, p)):
            if pp != a:
                continue
            g = list(f)
            coef = g[j]
            g[j] -= 1
            g[ent(c, other)] += 1
            total += HALF * coef * stein(tuple(g))
    return total


def stein_general(S, deg):
    """E_S[prod G^e] for rows x ~ N(0, S) (S symmetric 3x3, exact) by the general recursion
    E[G_ac f] = 9 S_ac E[f] + sum_b S_ab sum_{p<=q} E[df/dG_pq (delta_pb G_cq + delta_qb G_cp)].
    Output is polynomial in the entries of S: no eigenvalues, no square roots."""
    @lru_cache(maxsize=None)
    def E(e):
        if sum(e) == 0:
            return F(1)
        k = next(i for i, x in enumerate(e) if x)
        a, c = PAIRS[k]
        f = list(e)
        f[k] -= 1
        f = tuple(f)
        total = 9 * S[a][c] * E(f)
        for b in range(3):
            if S[a][b] == 0:
                continue
            for j, (p, q) in enumerate(PAIRS):
                if f[j] == 0:
                    continue
                for (pp, other) in ((p, q), (q, p)):
                    if pp != b:
                        continue
                    g = list(f)
                    coef = g[j]
                    g[j] -= 1
                    g[ent(c, other)] += 1
                    total += S[a][b] * coef * E(tuple(g))
        return total
    return {e: E(e) for e in monomials(deg)}


def mgf_table(deg):
    """Coefficients of det(I - T)^(-9/2) up to total degree deg, times prod(e!)."""
    def mul(P, Q):
        out = {}
        for a, x in P.items():
            for b, y in Q.items():
                k = tuple(i + j for i, j in zip(a, b))
                if sum(k) <= deg:
                    out[k] = out.get(k, 0) + x * y
        return {k: v for k, v in out.items() if v}

    def var(i, c=F(1)):
        return {tuple(int(j == i) for j in range(6)): c}

    one = {(0,) * 6: F(1)}
    t = [var(i) for i in range(6)]
    half = lambda P: {k: v / 2 for k, v in P.items()}
    T = [[t[0], half(t[3]), half(t[4])], [half(t[3]), t[1], half(t[5])], [half(t[4]), half(t[5]), t[2]]]

    def add(*ps):
        out = {}
        for s, P in ps:
            for k, v in P.items():
                out[k] = out.get(k, 0) + s * v
        return {k: v for k, v in out.items() if v}

    M = [[add((1 if i == j else 0, one), (-1, T[i][j])) for j in range(3)] for i in range(3)]
    det = add(
        (1, mul(M[0][0], add((1, mul(M[1][1], M[2][2])), (-1, mul(M[1][2], M[2][1]))))),
        (-1, mul(M[0][1], add((1, mul(M[1][0], M[2][2])), (-1, mul(M[1][2], M[2][0]))))),
        (1, mul(M[0][2], add((1, mul(M[1][0], M[2][1])), (-1, mul(M[1][1], M[2][0]))))))
    Z = add((1, one), (-1, det))          # det = 1 - Z, Z has no constant term
    series, term, c = dict(one), dict(one), F(1)
    for k in range(1, deg + 1):
        term = mul(term, Z)
        c = c * (F(9, 2) + k - 1) / k     # coefficient of Z^k in (1 - Z)^(-9/2)
        series = add((1, series), (c, term))
    return {e: v * prod_fact(e) for e, v in series.items()}


def prod_fact(e):
    out = 1
    for x in e:
        out *= factorial(x)
    return out


def scaling_exponents(e):
    m = [0, 0, 0]
    for j, (p, q) in enumerate(PAIRS):
        m[p] += e[j]
        m[q] += e[j]
    return m


if __name__ == "__main__":
    deg = int(sys.argv[1])
    out = sys.argv[2]
    t0 = time.time()
    mons = monomials(deg)
    st = {e: stein(e) for e in mons}
    t1 = time.time()
    mg = mgf_table(deg)
    t2 = time.time()
    mismatches = [e for e in mons if st[e] != mg.get(e, F(0))]
    nonzero = [e for e in mons if st[e] != 0]
    odd_scaling = [e for e in nonzero if any(x % 2 for x in scaling_exponents(e))]
    # Negative controls that must fail: wrong row count, wrong Stein factor (checked to degree 6).
    controls = {}
    for name, rows, half in (("rows_8", F(8, 2), F(1, 2)), ("stein_factor_1", F(9, 2), F(1))):
        ROWS, HALF = rows, half
        stein.cache_clear()
        bad = sum(1 for e in monomials(min(deg, 6)) if stein(e) != mg.get(e, F(0)))
        controls[name] = {"mismatches_to_degree_6": bad, "detected": bad > 0}
    ROWS, HALF = F(9, 2), F(1, 2)
    stein.cache_clear()
    # General covariance: (i) S = I/2 reproduces the universal table; (ii) diagonal S = L/2
    # obeys the scaling law prod lambda^(m/2); (iii) a non-diagonal S agrees with the
    # congruence G = R G' R^T, G' ~ diag (rotation by an exact rational orthogonal R).
    gdeg = min(deg, 6)
    half_I = [[F(1, 2) if i == j else F(0) for j in range(3)] for i in range(3)]
    gen_I = stein_general(half_I, gdeg)
    lam = [F(2), F(3, 5), F(7, 3)]
    gen_D = stein_general([[lam[i] / 2 if i == j else F(0) for j in range(3)] for i in range(3)], gdeg)
    scale_bad = 0
    for e, val in gen_D.items():
        m = scaling_exponents(e)
        pred = st[e]
        for i in range(3):
            pred *= lam[i] ** (m[i] // 2) if m[i] % 2 == 0 else 0
        if val != pred:
            scale_bad += 1
    # exact rational rotation: Cayley transform of a skew matrix
    R = [[F(1, 3) * x for x in row] for row in ([1, -2, 2], [2, -1, -2], [2, 2, 1])]
    SD = [[lam[i] / 2 if i == j else F(0) for j in range(3)] for i in range(3)]
    SR = [[sum(R[i][k] * SD[k][l] * R[j][l] for k in range(3) for l in range(3)) for j in range(3)] for i in range(3)]
    gen_R = stein_general(SR, 4)
    # E_SR[G_ac G_bd] via congruence from diagonal second moments, compared on all degree-2 entries
    def second(Sm, a, c, b, d):   # Isserlis for Wishart(9): 81 S_ac S_bd + 9 (S_ab S_cd + S_ad S_cb)
        return 81 * Sm[a][c] * Sm[b][d] + 9 * (Sm[a][b] * Sm[c][d] + Sm[a][d] * Sm[c][b])
    rot_bad = 0
    for e in monomials(2):
        if sum(e) != 2:
            continue
        idx = [PAIRS[j] for j in range(6) for _ in range(e[j])]
        (a, c), (b, d) = idx
        if gen_R[e] != second(SR, a, c, b, d):
            rot_bad += 1
    general = {"S_half_identity_matches_universal": all(gen_I[e] == st[e] for e in gen_I),
               "diagonal_scaling_mismatches": scale_bad, "checked_degree": gdeg,
               "rotated_second_moment_mismatches_vs_isserlis": rot_bad,
               "R_orthogonal": all(sum(R[i][k] * R[j][k] for k in range(3)) == (1 if i == j else 0)
                                   for i in range(3) for j in range(3))}
    report = {
        "scope": "bounded exact exploration; not a proof",
        "general_covariance": general,
        "degree": deg,
        "monomials": len(mons),
        "nonzero_universal_moments": len(nonzero),
        "stein_equals_mgf": not mismatches,
        "mismatch_examples": [list(e) for e in mismatches[:5]],
        "nonzero_with_half_integer_eigenvalue_power": len(odd_scaling),
        "negative_controls": controls,
        "sample": {",".join(map(str, e)): str(st[e]) for e in mons[:1] + [m for m in mons if sum(m) == 2][:6]},
        "E_trG": str(sum(st[tuple(int(j == i) for j in range(6))] for i in range(3))),
        "seconds": {"stein": round(t1 - t0, 2), "mgf": round(t2 - t1, 2)},
    }
    json.dump(report, open(out, "w"), indent=1)
    print(json.dumps({k: v for k, v in report.items() if k != "sample"}))
