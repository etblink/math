"""Exact count (C): how often the SO(9) type (l,0,0,0) occurs among the SU(2)-invariant vectors of the 48-Majorana Fock space.
Character = product over 24 pairs of opposite weights (q^{w/2} + q^{-w/2}); multiplicities by the Weyl denominator. Integer arithmetic only."""
import numpy as np
from itertools import product, permutations
# doubled weights: spinor (+-1)^4, colour (doubled) -2, 0, 2; half of a weight pair is +-w/2, so use units of 1/4 in space and 1/2 in colour
W=[(s,c) for s in product((1,-1),repeat=4) for c in (1,0,-1)]
pos=[w for w in W if (w[1],)+w[0] > tuple(-x for x in ((w[1],)+w[0]))]
assert len(pos)==24
n=24  # sum over 24 pairs of |s|=1, units 1/4 -> index offset 24, step 2
size=2*n+1; csz=2*8+1   # colour: 16 pairs... |c| sums to at most 8 in units 1/2 per pair
C=sum(abs(w[1]) for w in pos); csz=2*C+1
P=np.zeros((size,)*4+(csz,),dtype=np.int32)[::1]
# only even offsets occur after an even number of factors: store on the parity lattice
P=None
m=n+1  # values -24,-22,...,24 -> index (v+24)/2 after all factors; build by number of plus signs
A=np.zeros((m,m,m,m,2*C+1),dtype=np.int64)
A[0,0,0,0,C]=1  # start: all pairs choose the "low" end per coordinate, handled by shifts below
def shift(X,sp,c):
    Y=np.zeros_like(X); src=[];dst=[]
    for d in sp: 
        if d: dst.append(slice(1,None)); src.append(slice(None,-1))
        else: dst.append(slice(None)); src.append(slice(None))
    dst.append(slice(max(c,0),X.shape[4]+min(c,0))); src.append(slice(max(-c,0),X.shape[4]-max(c,0)))
    Y[tuple(dst)]=X[tuple(src)]; return Y
for s,c in pos:
    # exponent +w/2: coordinate k gets s_k (units 1/4); index counts how many +1 in coordinate k
    A=shift(A,[x==1 for x in s],c)+shift(A,[x==-1 for x in s],-c)
assert A.sum()==2**24
# weight of coordinate k in units 1/4: 2*idx-24; so weight = (idx-12)/2 : half-integers. colour weight = (c-C)/2
inv=A[...,C]-A[...,C+2] if C>=2 else None   # SU(2): multiplicity of spin 0 = dim(weight 0) - dim(weight 1), weight 1 = two half units
rho=(7,5,3,1)  # doubled rho of B4
def sign(p): return (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
def mult(l, inv=inv):  # l doubled highest weight
    t=0; lr=[l[k]+rho[k] for k in range(4)]
    for p in permutations(range(4)):
        for e in product((1,-1),repeat=4):
            mu=[lr[k]-e[k]*rho[p[k]] for k in range(4)]   # doubled weight
            idx=[x+12 for x in mu]
            if all(0<=i<m for i in idx): t+=sign(p)*int(np.prod(e))*int(inv[tuple(idx)])
    return t
print("SU(2)-invariant vectors:",int((inv).sum()))
for l in range(0,8): print("l =",l,"multiplicity of (l,0,0,0):",mult((2*l,0,0,0)))
# Colour triplets: a type (1,1,0,0) or (2,0,0,0) with colour spin 1 gives a gauge-invariant function f_i(x) = phi(|x|) sum_{j,a} x_{ja} w_{ija} of type (1,0,0,0).
tri=A[...,C+2]-A[...,C+4]
for name,l in (("(1,1,0,0)",(2,2,0,0)),("(2,0,0,0)",(4,0,0,0)),("(0,0,0,0)",(0,0,0,0))): print("colour triplets of type",name,":",mult(l,tri))
