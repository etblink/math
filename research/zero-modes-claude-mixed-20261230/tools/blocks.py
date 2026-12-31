"""Block tables and exact integer operators for the arrays of `lean/`; used by the generators next to it.

Four blocks of two triangles, block occupation k = 0..6. RR[x,a,k]: the 0,1,-1 matrix of K_{a,i} for i = (8,7,0)[x], U[x,a,k]: its unit (1 for i).
w1: the literal seed as arrays, op: a combination of contractions. The frame (triangle order, phases, reorder pairs) is `triangle_frame.json`;
sources are read through the Project Lead's `moments.py`, which checks their digests. Integers only (int64, sizes far below the limit).
"""
import json,sys
from itertools import product
from pathlib import Path
import numpy as np
HERE=Path(__file__).resolve().parent; LEAN=HERE.parent/'lean'; R=HERE.parents[2]
sys.path.insert(0,str(R/'research/zero-modes-20261223/triangle-moments-20261230'))
import moments as m; p=m.tables(m.pinned(R,'gamma'),'sourcePerm');s=m.tables(m.pinned(R,'gamma'),'sourceSign');seed=m.decode(m.pinned(R,'seed'))
d=json.load(open(HERE/'triangle_frame.json')); V=d['V'];ph=d['ph'];inv=[tuple(x) for x in d['inv']]
st=lambda z:[sum(((z>>V[j][x])&1)<<x for x in range(3)) for j in range(8)]
mk=lambda t:sum(1<<V[j][x] for j in range(8) for x in range(3) if t[j]>>x&1)
def Om(z): return (2*sum((z>>a)&(z>>b)&1 for a,b in inv)+sum(ph[j][t] for j,t in enumerate(st(z))))%4
I=(1,1j,-1,-1j)
def col(i,a,z):  # K e~_z = sum c e~_z'  with e~=i^Om e
    out={}
    for q in range(16):
        T=m.term(p,s,i,a,q); z2=z^T[2]; out[z2]=out.get(z2,0)+m.scalar_amp(T,z)
    return {k:c*I[(Om(z)-Om(k))%4] for k,c in out.items() if c}
tab={}
for i,a in product((8,7,0),range(3)):
    B=[]
    for b in range(4):
        L={}
        for t1,t2 in product(range(8),repeat=2):
            t=[0]*8; t[2*b],t[2*b+1]=t1,t2
            c=col(i,a,mk(t)); L[t1,t2]={}
            for k,x in c.items():
                r=st(k); 
                if all(r[j]==t[j] for j in range(8) if j//2!=b): L[t1,t2][r[2*b],r[2*b+1]]=x
        B.append(L)
    vals={x for L in B for r in L.values() for x in r.values()}
    tab[i,a]=B
ordr={0:[0],1:[1,2,4],2:[6,5,3],3:[7]}
Ns={k:[(t1,t2) for o1 in range(4) if 0<=k-o1<=3 for t1 in ordr[o1] for t2 in ordr[k-o1]] for k in range(7)}
AX=(8,7,0)
U={};RR={}
for x,i in enumerate(AX):
    for a in range(3):
        for k in range(7):
            M=[[] for _ in Ns[k]]; vals=set()
            for q,t in enumerate(Ns[k]):
                for r,v in tab[i,a][0][t].items():
                    y=v/2; e=0 if y.imag==0 else 1; vals.add(e); M[Ns[k].index(r)].append((q,int((y/(1j**e)).real)))
            assert len(vals)<=1; U[x,a,k]=vals.pop() if vals else None; RR[x,a,k]=[sorted(z) for z in M]
def mat(x,a,k):
    M=np.zeros((len(Ns[k]),)*2,dtype=object); M[:]=0
    for r,row in enumerate(RR[x,a,k]):
        for q,v in row: M[r,q]=v
    return M
MM={key:mat(*key) for key in RR}
sg={key:(-1 if U[key] else 1) for key in U}
w={k:np.zeros((len(Ns[k]),)*4,dtype=object) for k in range(7)}
for z,c in seed.items():
    t=st(z); k=bin(t[0]).count('1')+bin(t[1]).count('1')
    o=(-Om(z))%4; assert o%2==0
    w[k][tuple(Ns[k].index((t[2*b],t[2*b+1])) for b in range(4))]=c*(1 if o==0 else -1)
def opk(M,v):
    M=M.astype(np.int64); f=v.dtype
    out=np.zeros_like(v)
    for b in range(4): out=out+np.moveaxis(np.tensordot(M.astype(f),v,axes=(1,b)),0,b)
    return out
KS=range(1,6)
def op(c,v): # c: list (coef,x,a)
    return {k:opk(sum(co*MM[x,a,k] for co,x,a in c),v[k]) for k in v}
def lc(*t): return {k:sum(c*v[k] for c,v in t) for k in t[0][1]}
def mx(v): return max(int(np.abs(x).max()) for x in v.values())
def ip(u,v): return sum(int((u[k].astype(object)*v[k].astype(object)).sum()) for k in u)
def S(key): return {k:sg[key+(k,)] for k in KS}
def scal(s,v): return {k:s[k]*v[k] for k in v}
w0={k:w[k].astype(np.int64) for k in KS}
K=lambda a,y:(lambda v: op([(1,y,a)],v))
sq=lambda a,y:S((y,a))
w1={k:w[k].astype(np.int64) for k in range(7)}
def S(key): return {k:(-1 if U[key+(k,)]==1 else 1) for k in range(7)}
def dot(k,u,v): return int((u[k].astype(object)*v[k].astype(object)).sum())
def D(c,d,y,v): 
    a=K(c,y)(K(c,y)(v)); b=K(d,y)(K(d,y)(v)); return lc((1,scal(sq(c,y),a)),(-1,scal(sq(d,y),b)))
def Ee(c,d,y,v): return lc((1,K(c,y)(K(d,y)(v))),(1,K(d,y)(K(c,y)(v))))
def uu(c,d,y,k): return (1 if U[y,c,k]==1 else 0)+(1 if U[y,d,k]==1 else 0)
def rho(c,d,y,k):
    u=1
    for a,b in ((c,y),(d,y),(d,c)): u*= (1j if U[b,a,k]==1 else 1)
    return int(u.real)
def rr(c,d,y,e):
    A=lc((1,scal(sq(c,y),K(c,y)(K(c,y)(K(c,c)(e))))),(-1,scal(sq(d,y),K(d,y)(K(d,y)(K(c,c)(e))))))
    z=K(d,c)(e); C=lc((1,K(c,y)(K(d,y)(z))),(1,K(d,y)(K(c,y)(z))))
    return lc((1,A),(-1,scal({k:rho(c,d,y,k) for k in range(7)},C)))
def om(c,e): return lc((1,scal(sq(0,c),K(0,c)(K(0,c)(e)))),(1,scal(sq(1,c),K(1,c)(K(1,c)(e)))),(1,scal(sq(2,c),K(2,c)(K(2,c)(e)))))
def gg(c):
    a=om(c,w1); return lc((-471360,w1),(15824,a),(-121,om(c,a)))
