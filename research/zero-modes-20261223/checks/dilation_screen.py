"""Exact controls for the dilation minimum. Synthetic Gram data only."""
from fractions import Fraction as F
M = F(1)
cut = F(25, 66)
floor = F(529, 8)
def passes(A,B,C):
    assert A >= floor*M and B >= 0 and C*C <= A*B
    return C < 0 and C*C > B*(A-cut*M)
A,B = F(100),F(400)
for C in map(F, [0, -199, -200, 200]):
    assert passes(A,B,C) == (C == -200)
    for t in [F(1,8), F(1,2), F(1), F(8)]:
        assert A+2*t*C+t*t*B == A-C*C/B+B*(t+C/B)**2
assert not passes(A, F(0), F(0))
assert not passes(A,A-cut,-(A-cut))
assert F(99713,100000)**2 < 1-cut/floor < F(99714,100000)**2
print("PASS: 16 square completions, sign, parity, zero potential, strict edge, correlation")
