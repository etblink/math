"""Check the enhanced rank-two kernel projection in raw packed coordinates.
Requires NumPy >=2.0. No representative vectors or fitted moments are inputs.
"""
from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path
import hashlib
import json
import runpy
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions required")
base=Path("research/zero-modes-20261223/triangle-moments-20261230")
script=base/"moments.py"
assert hashlib.sha256(script.read_bytes()).hexdigest()=="2b3e409a3f448d253c83473dd2fe233f8121e746289e4fff3c20e07ad53a6597"
f=runpy.run_path(str(script))
gamma=f["pinned"](Path("."),"gamma")
perm,sign=f["tables"](gamma,"sourcePerm"),f["tables"](gamma,"sourceSign")
seed=f["decode"](f["pinned"](Path("."),"seed"))
edges,groups=f["make_graph"](perm,sign)
masks,_,_=f["active_masks"](seed,groups)
ops=f["build_ops"](masks,edges)
# Verify paired amplitudes on every active mask, not just the sample entries
# checked by the original build_ops.
for (axis,u,v,T,U),(ax,src,dst,sg,phase) in zip(edges,ops,strict=True):
    assert ax==axis
    assert U[:3]==T[:3] and U[3]^T[3]==(1<<u)^(1<<v)
    def coeff(z):
        return np.where(np.bitwise_count(masks&z[3])%2,-z[4],z[4])*(-1 if (z[5]-phase)%4==2 else 1)
    assert (U[5]-phase)%2==0
    a=coeff(T)+coeff(U)
    assert np.array_equal(np.flatnonzero(a),src) and np.array_equal(a[src],sg)

w=np.zeros(len(masks),dtype=np.int64)
ix=np.searchsorted(masks,list(seed))
w[ix]=list(seed.values())
assert sum(int(t)**2 for t in w)==8072064
zero=np.zeros_like(w)
squares=[8*j*j for j in range(1,9)]
D=prod(squares)


def projector(a,b,p):
    # Raw paired hops; reduce after each step. Intermediate bounds asserted
    # by step; the extra factor is at most max(squares)=512.
    for s in squares:
        r,i=f["step"](a,b,(1,1,0),ops)
        r,i=f["step"](r%p,i%p,(1,1,0),ops)
        assert s*(p-1)+32*(p-1)<2**63
        a,b=(s*a-r)%p,(s*b-i)%p
    return a,b


def prime(n):
    return n>1 and all(n%j for j in range(2,isqrt(n)+1))


def main():
    M,val=1,0
    details=[]
    for p in [1000000007,1000000009,998244353]:
        assert prime(p) and M%p
        u,v=projector(w%p,zero,p)
        # Q=DPker. Check a direct null residual modulo p.
        a,b=f["step"](u,v,(1,1,0),ops)
        assert not np.any(a%p) and not np.any(b%p)
        dot=sum(int(a)*int(b) for a,b in zip(w,u,strict=True))%p
        assert sum(int(a)*int(b) for a,b in zip(w,v,strict=True))%p==0
        val+=M*((dot-val)*pow(M,-1,p)%p)
        M*=p
        # A nonzero compressed derivative certifies a lost kernel component.
        a,b=f["step"](u,v,(0,0,1),ops)
        a,b=projector(a%p,b%p,p)
        nz=np.flatnonzero((a!=0)|(b!=0))
        assert len(nz)>0
        j=int(nz[0])
        details.append(dict(prime=p,residue=dot,derivative_mask=int(masks[j]),
                            derivative_residue=[int(a[j]),int(b[j])]))
    # 0 <= <w,Qw> <= D*N by the finite spectral theorem and known spectrum.
    assert M>D*8072064 and val<=D*8072064
    weight=F(val,D*8072064)
    assert weight==F(705491,4612608)
    print(json.dumps(dict(mask_count=len(masks),projection_scale=D,modulus=M,
                          exact_numerator=val,weight=str(weight),details=details),indent=2))


if __name__ == "__main__":
    main()
