"""Exact scalar arithmetic for the first-moment sharper Hardy endpoint.
The pointwise factorization and rank argument are separate analytical obligations.
"""
from fractions import Fraction as F
import json
S=F(183777,250000)
assert S>F(5,14) and (S-F(5,14))**2>F(1,7)
r2,r6=F(707107,500000),F(244949,100000)
assert r2>0 and r2**2>2 and r6>0 and r6**2>6
# h2(1/9)=(5 sqrt(2)+3 sqrt(6))/14.
cap=(5*r2+3*r6)/14
assert cap<F(103,100)
# Simpler formal route: affine majorant from (sqrt(u)-q)^2 >= 0.
terms=[(54,F(1),-F(1),F(943,1000)),(2,F(25),-F(9),F(4899,1000)),
       (6,F(73),-F(57),F(8165,1000)),(2,F(1),F(63),F(2828,1000))]
a=sum(w*(u/q+q)/2 for w,u,v,q in terms)/112
b=sum(w*v/q/2 for w,u,v,q in terms)/112
assert a+b/9<F(103,100)
K=(2*S/(2-F(103,100)))**2
assert K<F(23,10)
out={'affine_intercept':str(a),'affine_slope':str(b),'affine_cap':str(a+b/9),'S_upper':str(S),'sqrt2_upper':str(r2),'sqrt6_upper':str(r6),'cap_upper':str(cap),'rounded_cap':'103/100','K_upper':str(K),'K_upper_float':float(K),'K_target':'23/10','sufficient_ratio_threshold':'10/23'}
print(json.dumps(out,indent=2))
