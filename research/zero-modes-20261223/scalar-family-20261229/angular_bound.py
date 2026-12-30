"""Exact rational upper bound for the rank-three angular Hardy cutoff.
Only the stated analytic reduction is assumed; no Lean or literal contraction.
"""
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path
def sqrt_up(x,Q=10**12):
    assert x>=0
    n=isqrt((x.numerator*Q*Q)//x.denominator)
    return F(n+1,Q)
def integral(a,b,k):
    return (b**(k+1)-a**(k+1))/(k+1)
def binmass(a,b,k):
    return F(105,8)*(integral(a,b,k+2)-2*integral(a,b,k+4)+integral(a,b,k+6))
def H(y):
    return sum(sqrt_up(d*((1-y)*a+y*b)) for d,a,b in [(6,486,0),(8,488,128),(2,2,128)])/112
N=64
masses=[]; means=[]; bound=F(0)
for j in range(N):
    a,b=F(j,N),F(j+1,N)
    p=binmass(a,b,0); y=binmass(a,b,2)/(3*p)
    assert p>0 and a*a/3<=y<=b*b/3
    masses.append(p);means.append(p*y);bound+=p*H(y)
assert sum(masses)==1 and sum(means)==F(1,9)
c_up=F(ceil:=((bound*10**8).numerator+(bound*10**8).denominator-1)//(bound*10**8).denominator,10**8)
S_up=F(735108,1000000)
assert (S_up-F(5,14))**2>F(1,7)
assert 0<c_up<2
K=(2*S_up/(2-c_up))**2
assert K<F(7,3)
r=Path(__file__).with_name('mixture16.json')
v=min(json.loads(r.read_text())['scan'],key=lambda x:F(x['exact']))
ratio=F(v['exact'])
assert F(20,47)<ratio<F(3,7)
out=dict(bins=N,c_upper=str(c_up),S_upper=str(S_up),K_upper=str(K),K_upper_float=float(K),target='7/3',candidate_ratio=str(ratio),candidate_ratio_float=float(ratio),threshold='3/7',candidate_pass=True,conditional_kernel_norm_sq_lower_float=float(1-F(7,3)*ratio))
Path(__file__).with_name('angular_bound.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
