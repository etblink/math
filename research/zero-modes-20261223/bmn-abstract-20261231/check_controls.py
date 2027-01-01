"""Exact scalar/finite-dimensional counterexamples; no external deps."""
from fractions import Fraction as F

# Relaxed overlap 3/4 is false: K=U=span(e1,e2), w=3/5 e1+4/5 e3.
# Projection errors of the two reference vectors are zero.
rho, complement = F(3,5), F(4,5)
assert rho*rho + complement*complement == 1
assert rho <= F(3,4) and complement*complement <= F(3,4)
# The original, stricter constants give the exact contradiction margin.
bound = F(3,4)+(F(1,4)+F(3,16))**2
assert 2*F(1,8)**2 <= F(3,16)**2
assert bound == F(241,256) < 1
# c=1 cannot imply injection: K=span(e1), U=span(e2), x=e1.
x = (F(1), F(0))
pU = (F(0), x[1])
pUperp = (x[0], F(0))
assert sum(t*t for t in x) == sum(t*t for t in pUperp) == 1
assert pU == (0,0) and x != (0,0)
# Closed-range strengthened gap 2g is false: B=I on C, g=1, x=1.
assert 2*F(1)*F(1) > F(1)
print("Exact finite controls passed; endpoint upper bound", bound, "margin", 1-bound)
