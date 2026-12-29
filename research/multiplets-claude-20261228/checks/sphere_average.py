"""Exact average over n in S^8 of 16 a^(2m-1) (4 - 2a - 2b), a = |z.n|^2 = n8^2 + n7^2, b = |w.n|^2 = n6^2 + n5^2, against the closed form
kappa_m = 128 (m+3) (2m-1)! / ((4m+7) (9/2)(11/2)...(2m+5/2)),   and the elementary lower bound 4 * 8^(2-2m) from eight quarter turns.
Moments: E[prod n_i^(2 k_i)] = prod (2k_i-1)!! / (9 * 11 * ... (9 + 2K - 2)), K = sum k_i.  Python integers and Fractions only."""
from fractions import Fraction as F
from math import comb, factorial


def dfact(k):                                             # (2k-1)!!
    out = 1
    for j in range(1, 2 * k, 2):
        out *= j
    return out


def moment(ks):
    num, den = 1, 1
    for k in ks:
        num *= dfact(k)
    for j in range(sum(ks)):
        den *= 9 + 2 * j
    return F(num, den)


def E(p, q):                                              # E[a^p b^q]
    return sum(comb(p, i) * comb(q, j) * moment((i, p - i, j, q - j)) for i in range(p + 1) for j in range(q + 1))


for m in range(1, 9):
    k = 2 * m - 1
    direct = 16 * (4 * E(k, 0) - 2 * E(k + 1, 0) - 2 * E(k, 1))
    den = F(1)
    for j in range(k):
        den *= F(9, 2) + j
    closed = F(128 * (m + 3) * factorial(k), 4 * m + 7) / den
    assert direct == closed, (m, direct, closed)
    assert closed >= 4 * F(8) ** (2 - 2 * m)
    assert closed != 16 * (4 * E(k, 0) - 2 * E(k + 1, 0)), "control: the w-term matters"
    print(m, closed, float(closed), "lower bound", float(4 * F(8) ** (2 - 2 * m)))
print("PASS")
