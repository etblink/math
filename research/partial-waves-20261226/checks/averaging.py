"""Exact rational check (C) of step 3: for x a 9x3 matrix, M = x x^T, T = tr M,
sum_{a != b} (M_aa - M_bb)^2 + 4 M_ab^2 >= (8/9) T^2, and the constant is attained. Also the failure without the rank bound (M = 1)."""
import random
from fractions import Fraction as F
def f(M):
    n = len(M); T = sum(M[i][i] for i in range(n))
    return sum((M[a][a]-M[b][b])**2 + 4*M[a][b]**2 for a in range(n) for b in range(n) if a != b) / T**2
def gram(x): return [[sum(p*q for p, q in zip(r, s)) for s in x] for r in x]
random.seed(1)
lo = min(f(gram([[F(random.randint(-9, 9)) for _ in range(3)] for _ in range(9)])) for _ in range(4000))
print("random minimum", float(lo), lo >= F(8, 9))
# equality: columns orthogonal of equal length, all rows of equal length: 3 copies of a 3x3 matrix with these properties
x = [[F(v) for v in r] for r in ([1, 2, 2], [2, 1, -2], [2, -2, 1])] * 3
print("equality case", f(gram(x)), f(gram(x)) == F(8, 9))
print("rank 9, M = 1:", f([[F(int(i == j)) for j in range(9)] for i in range(9)]), "(so the rank bound is needed)")
