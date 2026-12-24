#!/usr/bin/env python3
"""Exact finite controls for the crosswalk between Claim A and the November 23 confinement manuscript. Integers and Fractions only.

These are controls on a representation-label comparison and on two elementary covering constants. They prove no operator statement.
"""
from fractions import Fraction as F
from itertools import product

SLOW = [(0, 0, 0, 0), (2, 0, 0, 0), (4, 0, 0, 0), (2, 2, 0, 0), (2, 2, 2, 0),
        (1, 1, 1, 1), (1, 1, 1, -1), (3, 1, 1, 1), (3, 1, 1, -1)]  # the nine Spin(8) types of the 256-dimensional vacuum, doubled


def interlaces(l, n):  # B4 -> D4 branching, doubled weights, equal parity assumed
    return l[0] >= n[0] >= l[1] >= n[1] >= l[2] >= n[2] >= l[3] >= abs(n[3])


def compatible(l):
    return any(n[0] % 2 == l[0] % 2 and interlaces(l, n) for n in SLOW)


count, wrong, wrong_l2 = [0, 0], 0, 0
for parity in (0, 1):
    r = range(parity, 27, 2)
    for l in product(r, repeat=4):
        if l[0] >= l[1] >= l[2] >= l[3]:
            count[parity] += 1
            wrong += (not compatible(l)) != (l[1] + l[2] >= 6)      # doubled: lambda2 + lambda3 >= 3
            wrong_l2 += (not compatible(l)) != (l[1] >= 4)           # control: lambda2 >= 2 alone must fail
print("dominant weights checked (integral, half-integral):", count)
print("vacuum-excluded differs from lambda2+lambda3 >= 3 at", wrong, "weights; control lambda2 >= 2 differs at", wrong_l2)
assert wrong == 0 and wrong_l2 > 0

# Colour net: nonzero integer vectors in [-m,m]^3, normalised. Rounding m*v moves it by at most sqrt(3)/2, so sin^2(angle) <= 3/(4 m^2).
print("m  cos^2 lower bound  (|y|/|u|)^2 upper bound on the valley line")
for m in (7, 8, 16, 32):
    s = F(3, 4 * m * m)
    print(m, 1 - s, s / (1 - s))
# Largest cell with the sharp fermion constant at lambda2+lambda3 = 3: sqrt2 r > 8 sqrt2 |y|, that is (|y|/|u|)^2 < 1/64.
fine = {m: F(3, 4 * m * m) / (1 - F(3, 4 * m * m)) < F(1, 64) for m in (6, 7, 8)}
print("net meets the sharp-constant cell size 1/8:", fine)
assert fine == {6: False, 7: True, 8: True}
