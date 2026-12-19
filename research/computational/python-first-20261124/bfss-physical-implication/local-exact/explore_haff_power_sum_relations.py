"""Exact check (Python, bounded) that the Lean relations of BFSSFixed52HaffPowerSum,
taken literally, determine the trial's moments and reproduce the pinned audit.

Relations used (A = K^-1, triples alpha I + beta A + gamma A^2 over Q[e1,e2,e3]):
  haff_pw : M(k+1,w) = 1/2 A [9 M(k,w) + T_k(w) + 2i M(k+1,w-i) + 4j M(k+2,w-j) + 6l M(k+3,w-l)]
  tm0/1/2 : T_0 = 0, T_1(w) = M(1,w) + M(0,w+i), T_2(w) = 2 M(2,w) + M(1,w+i) + M(0,w+j)
  mom_zero, scalar_* : M(0,w) = E[pw w] I, E[pw(w+i)] = tr M(1,w), E[pw(w+j)] = tr M(2,w),
                       E[pw(w+l)] = tr M(3,w)
  mom_ch  : 6 M(k+3,w) = 6 M(k+2,w+i) - 3 M(k+1,w+2i) + 3 M(k+1,w+j) + M(k,w+3i)
                         - 3 M(k,w+i+j) + 2 M(k,w+l)
  ch_elem : A^3 = e1 A^2 - e2 A + e3 I
Here w = (i,j,l) indexes p1^i p2^j p3^l, p_m = tr G^m. M(3,w) is always taken from haff_pw
(k = 2); M(m,w) for m >= 4 from mom_ch. The results are converted to the audit basis
s = p1, u = (p1^2 - p2)/2, v = (p1^3 - 3 p1 p2 + 2 p3)/6 and compared with `covmoment` of
the pinned determinant-MGF audit for all 203 requests of Gram weight <= 11.
Usage: python3 -I explore_haff_power_sum_relations.py [OUT_JSON]
"""
import hashlib, json, sys
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path

D = Path(__file__).resolve().parent
sys.path.insert(0, str(D))
from explore_haff_invariant_recursion import (  # noqa: E402  (same directory, pinned below)
    padd, pmul, tadd, tA, ttr, scal, ZT, audit_covmoment, to_audit_keys, requests, blob)

DEP = "explore_haff_invariant_recursion.py"


def make(nine=9, ch_two=2):
    @lru_cache(maxsize=None)
    def M(k, i, j, l):
        if min(i, j, l) < 0:
            return ZT
        if k == 0:
            return scal(E(i, j, l))
        if k <= 3:
            return haff(k - 1, i, j, l)
        k0 = k - 3  # mom_ch
        t = tadd((6, M(k0 + 2, i + 1, j, l)), (-3, M(k0 + 1, i + 2, j, l)), (3, M(k0 + 1, i, j + 1, l)),
                 (1, M(k0, i + 3, j, l)), (-3, M(k0, i + 1, j + 1, l)), (ch_two, M(k0, i, j, l + 1)))
        return tadd((F(1, 6), t))

    def T(k, i, j, l):
        if k == 0:
            return ZT
        if k == 1:
            return tadd((1, M(1, i, j, l)), (1, M(0, i + 1, j, l)))
        if k == 2:
            return tadd((2, M(2, i, j, l)), (1, M(1, i + 1, j, l)), (1, M(0, i, j + 1, l)))
        raise ValueError(k)

    @lru_cache(maxsize=None)
    def haff(k, i, j, l):
        t = tadd((nine, M(k, i, j, l)), (1, T(k, i, j, l)),
                 (2 * i, M(k + 1, i - 1, j, l)), (4 * j, M(k + 2, i, j - 1, l)),
                 (6 * l, M(k + 3, i, j, l - 1)))
        return tadd((F(1, 2), tA(t)))

    @lru_cache(maxsize=None)
    def E(i, j, l):
        if (i, j, l) == (0, 0, 0):
            return {(0, 0, 0): F(1)}
        if i > 0:
            return ttr(M(1, i - 1, j, l))
        if j > 0:
            return ttr(M(2, i, j - 1, l))
        return ttr(M(3, i, j, l - 1))

    return M


def suv_to_psum(a, b, c):
    """s^a u^b v^c as {(i,j,l): coeff} in p1^i p2^j p3^l."""
    s = {(1, 0, 0): F(1)}
    u = {(2, 0, 0): F(1, 2), (0, 1, 0): F(-1, 2)}
    v = {(3, 0, 0): F(1, 6), (1, 1, 0): F(-1, 2), (0, 0, 1): F(1, 3)}
    out = {(0, 0, 0): F(1)}
    for base, n in ((s, a), (u, b), (v, c)):
        for _ in range(n):
            out = pmul(out, base)
    return out


def compare(M, cov):
    bad = 0
    for (a, b, c), p in requests():
        t = tadd(*[(x, M(p, *w)) for w, x in suv_to_psum(a, b, c).items()])
        mine = to_audit_keys(t, p)
        ref = {k: v for k, v in cov((a, b, c), p).items() if v}
        bad += mine != ref
    return bad


def main():
    dep = (D / DEP).read_bytes()
    cov = audit_covmoment()
    M = make()
    bad = compare(M, cov)
    ctrl = {"rows_8": compare(make(nine=8), cov), "ch_p3_coefficient_1": compare(make(ch_two=1), cov)}
    keys = sorted({(p, i, j, l) for p in range(4) for i in range(12) for j in range(6) for l in range(4)
                   if p + i + 2 * j + 3 * l <= 11})
    rec = {
        "schema": "fixed52-haff-power-sum-relations-v1",
        "evidence_type": "exact computation (C) of the Lean relations taken literally; not Lean",
        "lean_module": "BFSSFixed52HaffPowerSum (blob 9b67ab6e76ec8c739edf7b88f3236f59df3043cc)",
        "script_blob": blob(Path(__file__).read_bytes()),
        "helper": {DEP: blob(dep)},
        "audit_requests_compared": sum(1 for _ in requests()),
        "mismatches": bad,
        "power_sum_keys_weight_le_11_k_le_3": len(keys),
        "coefficient_terms_power_sum_table": sum(len(M(*k)[x]) for k in keys for x in range(3)),
        "negative_controls_mismatches": ctrl,
    }
    print(json.dumps(rec, indent=1))
    assert bad == 0 and all(v > 0 for v in ctrl.values())
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(rec, indent=1) + "\n")


if __name__ == "__main__":
    main()
