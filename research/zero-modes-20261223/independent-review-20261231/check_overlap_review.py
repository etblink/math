"""Exact rational controls for the overlap correction and finite-vector criterion.
No Lean check or proof of BFSS input estimates. See LEAD_THREE_REVIEW_SYNTHESIS.md.
"""
from fractions import Fraction as F

# Gram on span (e1,e2,w), with e1,e2 orthonormal and <e1,w>=a,<e2,w>=0.
# Energy matrix diag(0,0,L); then 2G-E has a 2x2 minor 2(2-L)-4a^2.
L = F(3, 2)
def minor(a, energy):
    return 2 * (2 - energy) - 4*a*a
for n in [2, 3, 10, 100, 1000]:
    a = F(n-1, 2*n)
    assert minor(a, L) > 0  # strict sub-gap despite reaching threshold in limit
    assert L / (1-a*a) < 2
assert minor(F(1, 2), L) == 0
assert minor(F(3, 4), L) < 0

# Separate limsups are conservative: anticorrelation can make each quotient < 2.
cases = [(F(3,4),F(1,2)), (F(0),F(3,2))]
assert all(energy/(1-a*a) < 2 for a,energy in cases)
assert max(a*a for a,_ in cases) > 1-max(energy for _,energy in cases)/2

# Improved projection test at squared gap 2.
# eta^2 <= 1/32 < (3/16)^2 when both d_i <= 1/8.
eta_sq = 2*F(1,8)**2
assert eta_sq < F(3,16)**2
# rho<=1/4, r<=3/2 then rank <= 2 would force this sum to be >= 1.
bound = F(3,4) + (F(1,4)+F(3,16))**2
assert bound == F(241,256) < 1
print("Overlap boundary, anticorrelated limsups, and rational tolerances checked.")
print("Improved finite-test upper bound:", bound, "; contradiction margin:", 1-bound)
