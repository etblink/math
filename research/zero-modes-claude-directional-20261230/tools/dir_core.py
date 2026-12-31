"""Cores, derivative arrays and exact inner products at an integer point (numbers only; every number used in Lean is proved there)."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
D_HERE=Path(__file__).resolve().parent; sys.path.insert(0,str(D_HERE.parents[1]/'zero-modes-claude-mixed-20261230/tools')); sys.path.insert(0,str(D_HERE))
D_LEAN=D_HERE.parent/'lean'; D_CHECKS=D_HERE.parent/'checks'
from blocks import *
from gram_values import UU
from fractions import Fraction as F
def tz(X,d,c): return X[c]*(10*X[d]**2-2*sum(a*a for a in X)-4*X[c]**2)
def Z(P): return [(P[x],x,x) for x in range(3)]
def phi(P):
    z=Z(P); s=sum(a*a for a in P); z1=op(z,w1); acc=lc((40*s,z1),(-1,op(z,op(z,z1))))
    for d,c in ((0,1),(0,2),(1,2)):
        T=[(P[d],d,c),(-P[c],c,d)]; acc=lc((1,acc),(-1,scal(S((d,c)),op(T,op(T,z1)))))
    return acc
def h3(P): return lc(*[(tz(P,d,c),UU[c,d]) for c in range(3) for d in range(3) if c!=d])
def inv(P):
    a,b,c=[x*x for x in P]; return a+b+c,a*b+a*c+b*c,a*b*c
CORES=[('S',p) for p in range(1,7)]+[('Phi',2),('Phi',4),('Phi',5),('H3',2),('H3',4),('H3',5)]
deg=lambda a:a[1]+(0 if a[0]=='S' else 3)
def dotx(u,v):
    t=0
    for k in range(7):
        a=u[k].ravel();b=v[k].ravel(); M=1<<30
        a0=a%M;a1=a//M;b0=b%M;b1=b//M
        f=lambda x,y:sum(int(s) for s in np.add.reduceat((x>>15)*y,np.arange(0,len(x),4096)))*32768+sum(int(s) for s in np.add.reduceat((x&32767)*y,np.arange(0,len(x),4096)))
        t+=f(a0,b0)+M*(f(a0,b1)+f(a1,b0))+M*M*f(a1,b1)
    return t
def add(P,j,h=1): Q=list(P);Q[j]+=h;return tuple(Q)
def point(P):
    z=Z(P); s=inv(P); C={};D={};e=[tuple(int(i==j) for i in range(3)) for j in range(3)]
    kj=lambda j,v:op([(1,j,j)],v)
    base={'S':(w1,lambda j:{k:0*w1[k] for k in w1},8),'Phi':(phi(P),None,6),'H3':(h3(P),None,6)}
    der={'Phi':phi,'H3':h3}
    for f,(v,d0,n) in base.items():
        ds=[]
        for j in range(3):
            if f=='S': ds.append(d0(j))
            else:
                g=der[f]; a=lc((1,g(add(P,j))),(-1,g(add(P,j,-1))),(-2,g(e[j]))); assert all((a[k]%2==0).all() for k in a); ds.append({k:a[k]//2 for k in a})
        for p in range(n+1):
            C[f,p]=v;D[f,p]=ds
            ds=[lc((1,kj(j,v)),(1,op(z,ds[j]))) for j in range(3)]; v=op(z,v)
    return C,D,kj
