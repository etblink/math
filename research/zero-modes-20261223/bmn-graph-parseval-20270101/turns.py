"""Exact CAR word and finite spin action checks. Run with the repository root."""
import sys, runpy, io, contextlib, json
from pathlib import Path
from itertools import combinations
import numpy as np
if not __debug__: raise RuntimeError("assertions required")
base=Path(sys.argv[1])/'research/zero-modes-20261223/bmn-odd-remainder-20270101/check.py'
with contextlib.redirect_stdout(io.StringIO()):
    d=runpy.run_path(str(base))
G=d['G']; I=d['I']; B=d['B']; planes=d['planes']
# i^r X^x Z^z, with bit j denoting complex mode j. Majorana 1 is Y.
def mul(a,b):
    r,x,z=a; s,y,w=b
    return ((r+s+2*(z&y).bit_count())%4,x^y,z^w)
one=(0,0,0)
def neg(a):return mul((2,0,0),a)
def major(p,c):
    j=3*(p//2)+c
    return (p%2,1<<j,(1<<(j+p%2))-1)
labels=[major(p,c) for c in range(3) for p in range(16)]
for a in labels:
    assert mul(a,a)==one
    for b in labels:
        if a!=b:assert mul(a,b)==neg(mul(b,a))
def factors(A):
    for c in range(3):
        for p,q in combinations(range(16),2):
            if A[p,q]:
                w=mul(major(p,c),major(q,c))
                yield w if A[p,q]==1 else neg(w)
parity=(0,0,(1<<24)-1)
def product(ws):
    z=one
    for w in ws:z=mul(z,w)
    return z
for i,j in combinations(range(9),2):
    A=G[i]@G[j]; ws=list(factors(A))
    assert len(ws)==24 and product(ws)==parity
    assert product([neg(ws[0])]+ws[1:])==neg(parity)
    for a in ws:
        assert mul(a,a)==neg(one)
        assert all(mul(a,b)==mul(b,a) for b in ws)
    for c in range(3):
        for p in range(16):
            a=major(p,c)
            t,=[w for w in ws if mul(w,a)!=mul(a,w)]
            q,=np.flatnonzero(A[p])
            assert mul(t,a)==(neg(major(int(q),c)) if A[p,q]==1 else major(int(q),c))
# Rational half-angle parameter r. Each side of R(t)^T B^T S(t)
# = S(t) B^T has degree at most 6 after clearing (1+r²)^3.
# S=cos(t/2) I - sin(t/2) A. x'_i = cos(t) x_i - sin(t) x_j.
for i,j in planes:
    A=G[i]@G[j]
    for r in range(-3,4):
        den=1+r*r; c=1-r*r; s=2*r
        S=c*I-s*A
        R=den**2*np.eye(9,dtype=np.int64)
        R[i,i]=R[j,j]=c*c-s*s; R[i,j]=-2*c*s; R[j,i]=2*c*s
        for family in (G,B):
            for l in range(9):
                lhs=sum(int(R[k,l])*family[k].T for k in range(9))@S
                assert np.array_equal(lhs,den**2*S@family[l].T)
print(json.dumps(dict(full_turn_parity=36,negative_controls=36,
    majorana_conjugations=36*48,finite_covariance_polynomials=4*2*9,
    parameter_values=7,degree_bound=6),indent=2))
