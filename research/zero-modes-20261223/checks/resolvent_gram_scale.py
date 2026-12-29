"""Finite algebra control and numerical scale illustration; no BFSS input."""
from fractions import Fraction as F
from math import sqrt, exp

lam = [F(0), F(1,1000), F(4)]
mu = F(1,100)
V = [[F(1),F(0)],[F(1),F(1)],[F(0),F(1)]]
Y = [[F(9,10),F(1,10)],[F(4,5),F(1)],[F(1,1000),F(3,1000)]]
A = [1+x/mu for x in lam]
U = [[v/a for v in row] for row,a in zip(V,A)]
R = [[sum(V[k][i]*U[k][j] for k in range(3)) for j in range(2)] for i in range(2)]
L = [[sum(V[k][i]*Y[k][j]+Y[k][i]*V[k][j]-A[k]*Y[k][i]*Y[k][j]
          for k in range(3)) for j in range(2)] for i in range(2)]
D = [[sum(A[k]*(Y[k][i]-U[k][i])*(Y[k][j]-U[k][j])
          for k in range(3)) for j in range(2)] for i in range(2)]
assert all(R[i][j]-L[i][j]==D[i][j] for i in range(2) for j in range(2))
assert D[0][0]>0 and D[0][0]*D[1][1]-D[0][1]**2>0
print('exact variational identity and strict error positivity: PASS')
print('R=',R,'L=',L)
# Omission of the energy term gives a false lower bound.
wrong = L[1][1] + sum((A[k]-1)*Y[k][1]**2 for k in range(3))
assert wrong > R[1][1]
# Two-dimensional Gram with positive determinant and negative eigenvalues.
assert (-1)*(-1)>0 and -1<0
print('omitted-energy and determinant-only controls: PASS')
C = (sqrt(132/25)+sqrt(132/25+16*sqrt(66/25)*exp(-2)))/2
print('C=',C)
for S in (10,20,30,40):
    print(S,exp(-2*S),(C/S)**2)
