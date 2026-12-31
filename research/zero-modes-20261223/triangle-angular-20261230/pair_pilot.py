"""Ordered rectangular transition test for one spare direction at (1,2,3).
The inputs are integer core arrays before the scalar factors in CoreValue.
"""
import json
import numpy as np
from itertools import product
from angular_blocks import (AX, R, B, local, action, S, P, IDX, ix, arrays, apply,
                            lin, size, sp, mult)

x=(1,2,3)
A,_=arrays(x)
core=('S',6)
v=A[:,ix[core]]
assert size(v)<2**50
i=AX[0]
M=R(1,i)
N=sum(x[a]*B(1,0,a) for a in range(3))
def pair(k):
    return list(product(sorted(S[k]),repeat=2))
def integer_dot(a,b):
    return sum(int(x)*int(y) for x,y in zip(a.flat,b.flat))
def table(t,left,right,h):
    def code(q):return q[0]+64*q[1]
    ids={code(q):j for j,q in enumerate(right)}
    return sp(len(left),len(right),((i,ids[q],c) for i,r in enumerate(left)
        for (q,g),c in t.get(code(r),{}).items() if q in ids and g==h))
def source(qs):
    return np.array([[v[IDX[tuple(sorted(a+b))]] for b in qs] for a in qs],dtype=np.int64)
def pilot(k):
    lo,hi=pair(k),pair(k+1)
    a,b=source(lo),source(hi)
    def test(mat):
        t=local(mat,True)
        high=np.stack([apply(table(t,hi,lo,h),a) for h in (0,1)])
        low=np.stack([apply(table(t,lo,hi,h),b.T).T for h in (0,1)])
        combined=lin((1,high),(1,low))
        sorted_out=apply(action(mat,True),v).reshape(2,len(P))
        idx={q:j for j,q in enumerate(P)}
        pos=np.array([[idx[tuple(sorted(r)),tuple(sorted(s))] for s in lo] for r in hi])
        assert np.array_equal(combined,sorted_out[:,pos])
        return high,low,combined
    h,l,r=test(M)
    p,q,beta=test(N)
    tau=integer_dot(r,r)
    corr=integer_dot(beta,r)
    return dict(k=k,shape=list(r.shape),tau=tau,tau_interference=2*integer_dot(h,l),
                beta_dot=corr,beta_dot_interference=integer_dot(p,l)+integer_dot(q,h))
print(json.dumps({'core':core,'point':x,'spare_row':1,'colour':0,
    'ordered_orientation_only':[pilot(k) for k in (2,3)]},indent=2))
