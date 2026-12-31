"""R1. Exact expansion of D_v(h,m)^2 in the Weyl-Clifford algebra, all coefficients, all spinors by polarisation."""
import itertools, numpy as np
from literal import *
def canon(n,d):
    idx=np.indices((n,)*d).reshape(d,-1); so=np.sort(idx,axis=0); w=n**np.arange(d)[::-1]; return w@so
C2,C3,C4=canon(27,2),canon(27,3),canon(27,4)
def poly(t,c): return np.bincount(c,weights=t.reshape(-1).astype(float),minlength=t.size)
def sq(v):
    """pieces of 2*D^2"""
    k,q,l=charge(v); r={}
    r['pp']=k.T@k
    r['xp_m']=2*np.einsum('sa,sb->ab',l,k)                       # 2V k.p  mass   [x_a p_b]
    r['xxp_h']=2*np.einsum('sab,sc->abc',q,k)                    # [x_a x_b p_c] units sqrt2 h
    r['c_m']=np.einsum('sa,sa->',k,l)                            # -i sum k.grad V
    r['c_h']=2*np.einsum('sa,sab->b',k,q)
    r['V4']=poly((q.reshape(48,-1).T@q.reshape(48,-1)),C4)       # units 2 h^2
    r['V3']=poly(2*np.einsum('sab,sc->abc',q,l),C3)              # units sqrt2 h m
    r['V2']=poly(l.T@l,C2)
    Mm=k@l.T; r['tt_m']=Mm-Mm.T                                  # 2D^2 contains -i theta^t N theta
    Mh=2*np.einsum('ra,sab->rsb',k,q); r['tt_h']=Mh-Mh.transpose(1,0,2)
    return r
def quad_h4():
    t=np.zeros((27,)*4,int)
    for i,j in itertools.combinations(range(9),2):
        b=np.zeros((3,27,27),int)
        for A,B,C in itertools.permutations(range(3)): b[A,3*i+B,3*j+C]+=eps[A,B,C]
        t+=np.einsum('sab,scd->abcd',b,b)
    return poly(t,C4)
V4=quad_h4()
cub=np.zeros((27,)*3,int)
for A,B,C in itertools.permutations(range(3)): cub[0+B,3+C,6+A]+=eps[A,B,C]       # <x0 x x1,x2>
V3=poly(cub,C3)
def rhs(v):
    n=int(v@v); R=np.array([[s[j]*(v@G[i]@G[j]@T@v) for j in range(9)] for i in range(9)]); assert (R==-R.T).all()
    c=np.array([v@G[j]@v for j in range(9)]); r={}
    I3=np.eye(3,dtype=int)
    r['pp']=n*np.eye(27,dtype=int)
    r['xp_m']=2*np.kron(R.T,I3)                                  # 2 p.Rx = 2 p_i R_ij x_j  -> [x_j p_i]
    g=np.zeros((27,27,27),int)                                   # 2h sum_j c_j p.ad(x_j)x
    for j in range(9):
        for i in range(9):
            for A,B,C in itertools.permutations(range(3)): g[3*j+B,3*i+C,3*i+A]+=2*c[j]*eps[A,B,C]
    r['xxp_h']=(g+g.transpose(1,0,2))/2
    r['c_m']=0; r['c_h']=np.zeros(27)
    r['V4']=n*V4; r['V3']=-12*n*V3; r['V2']=poly(n*np.kron(np.diag(s*s),I3),C2)
    # theta terms of 2D^2: i theta^t(3/2 m T - h K_j g_j)theta |v|^2 + m i theta^t S(R) theta + h i theta^t ad(c_j x_j) theta
    r['tt_m']=-(3*n*np.kron(T,I3)/2+np.kron(spin(R),I3)/4)
    Kh=np.zeros((48,48,27))
    for j in range(9):
        for B in range(3):
            a=ad(I3[B]); Kh[:,:,3*j+B]=-(-n*np.kron(G[j],a)+c[j]*np.kron(I16,a))
    r['tt_h']=Kh
    return r,R
tests=[I16[a] for a in range(16)]+[I16[a]+I16[b] for a,b in itertools.combinations(range(16),2)]
avg=np.zeros((9,9),int)
for t,v in enumerate(tests):
    a=sq(v); b,R=rhs(v)
    for key in a: assert np.array_equal(np.asarray(a[key],float),np.asarray(b[key],float)), (t,key)   # strict equality, no tolerance
    if t<16: avg+=R
assert not avg.any()
print("D_v^2 = |v|^2 H(h,m) + m J(R(v)) + h sum_j (v.g_j v) Gauge(x_j): all coefficients equal,",len(tests),"polarisation vectors")
# --- the three spinors of the review (squared length 4)
planes=[(0,1),(3,4),(5,6),(7,8)]
def Rm(v): return np.array([[s[j]*(v@G[i]@G[j]@T@v) for j in range(9)] for i in range(9)])
for nm,v in [('u',u2),('a=g0g2u',G[0]@G[2]@u2),('b=g0g3u',G[0]@G[3]@u2),("b'=g5g7u",G[5]@G[7]@u2)]:
    R=Rm(v); off=R.copy()
    for i,j in planes: off[i,j]=off[j,i]=0
    assert not off.any() and v@v==4; print(nm,[R[p]//4 for p in planes],sum(R[p] for p in planes)//4)
b,bp=G[0]@G[3]@u2,G[5]@G[7]@u2; print("b in span of J-orbit of b'? b=",b,"b'=",bp)
# --- covariance [J(F),D_v] = i D_{S(F)v}, every within-block plane; failure of one mixed plane as control
def cov(F,v):
    k,q,l=charge(4*v); Sv=spin(F)@v; k2,q2,l2=charge(Sv); S4=np.kron(spin(F),np.eye(3,dtype=int)); Fx=np.kron(F,np.eye(3,dtype=int))
    k,q,l=k/4,q/4,l/4
    ok=lambda A,B: (A==B).all()
    return ok(S4@k-4*k@Fx,k2), ok(np.einsum('rs,sab->rab',S4,q)-4*np.einsum('sac,cb->sab',q,Fx)-4*np.einsum('scb,ca->sab',q,Fx),q2), ok(S4@l-4*l@Fx,l2)
for v in list(I16)+[u2]:
    for i,j in itertools.combinations(range(9),2):
        w=(i<3)==(j<3); assert cov(E(i,j),v)[:2]==(True,True) and (cov(E(i,j),v)[2] or not w)
assert not all(cov(E(0,3),v)[2] for v in I16)
print("covariance: massless charge under all 36 planes, massive under the 18 within-block planes; mixed plane 03 fails for the mass term")
for i,j in planes[1:]: assert not (spin(E(0,1)-E(i,j))@u2).any()
print("sum-zero torus fixes u")
# --- central turn
def pf(A):
    A=[[__import__('fractions').Fraction(int(x)) for x in r] for r in A]; r=1
    while A:
        j=next(j for j,x in enumerate(A[0]) if x)
        if j!=1:
            A[1],A[j]=A[j],A[1]
            for z in A: z[1],z[j]=z[j],z[1]
            r=-r
        p=A[0][1]; r*=p; n=len(A)
        A=[[A[i][k]-(A[0][i]*A[1][k]-A[0][k]*A[1][i])/p for k in range(2,n)] for i in range(2,n)]
    return r
nat=[None]*48
for al in range(16):
    for A in range(3): nat[2*(3*(al//2)+A)+al%2]=3*al+A
for i,j in planes:
    M=np.kron(G[i]@G[j],np.eye(3,dtype=int))[np.ix_(nat,nat)]; print("plane",(i,j),"exp(-2 pi i J)= Pf * native parity, Pf =",pf(M))
print("T grading Pf =",pf(np.kron(T,np.eye(3,dtype=int))[np.ix_(nat,nat)]))
