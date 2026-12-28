"""Exact arithmetic checks for the analytical estimates, not an operator test."""
from fractions import Fraction as F
from itertools import product
import json

def checks():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    comparison = angular = equalities = 0
    for c, k, C, N, q, R in product((F(1,3), F(1), F(7,2)), (F(0), F(2,3), F(3)),
                                    (F(0), F(7,3)), (F(1), F(9,4)), (F(0), F(1), F(9)), (F(0), F(1), F(5))):
        Q = q+C*N
        if c*R > Q:
            continue
        alpha, beta, eta = c/(4*(c+k)), c/2, c/(2*(c+k))
        U = q+k*R
        for t in (F(0), U, 2*U):
            p = U-t/2
            assert Q >= alpha*t+beta*R+eta*p
            comparison += 1
    for a,b,d,r in product((F(1,8),F(1),F(7,3)), (F(1,4),F(2),F(9,2)),
                            (F(0),F(1,3),F(5),F(37)), (F(1,17),F(1,2),F(1),F(6),F(101))):
        u,v = a*d*d/(r*r),b*r/2
        lhs = (u+2*v)**3-27*u*v*v
        assert lhs == (u-v)**2*(u+8*v) >= 0
        assert (u+2*v)**3 >= 27*a*b*b*d*d/4
        angular += 1
    # Construct exact equality cases by choosing alpha so r^3=2 alpha d^2/beta.
    for b,d,r in product((F(1,4),F(2),F(9,2)), (F(1,3),F(5),F(37)), (F(1,17),F(1),F(101))):
        a=b*r**3/(2*d*d)
        assert (a*d*d/r**2+b*r)**3 == 27*a*b*b*d*d/4
        equalities += 1
    # Negative control: no linear moment gives inf_r a*d^2/r^2=0 for any d.
    assert F(37)**2/F(10**9)**2 < F(1,10**6)
    return {"coercivity_rational_samples": comparison, "AM_GM_rational_samples": angular,
            "constructed_exact_equality_cases": equalities,
            "negative_control_no_moment": "centrifugal energy can go to zero at infinity"}

if __name__ == "__main__":
    print(json.dumps(checks(), indent=2, sort_keys=True))
