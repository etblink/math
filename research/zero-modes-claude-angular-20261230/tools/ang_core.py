"""Bilinears  Qh(w;a,b) = sum_s w(s,t) T_(s,a) T_(t,b),  T = sqrt2 theta,  w = 1 or gamma_i gamma_j, on block states (numbers only)."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
A_HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(A_HERE.parents[1]/'zero-modes-claude-directional-20261230/tools'))
from dir_core import *
def gperm(i): return p[i],s[i]          # gamma_i(s,p[i][s]) = s[i][s]
def word(i,j):                            # gamma_i gamma_j as signed permutation; i==j: identity
    if i==j: return list(range(16)),[1]*16
    pi,si=gperm(i);pj,sj=gperm(j)
    return [pj[pi[x]] for x in range(16)],[si[x]*sj[pi[x]] for x in range(16)]
md=lambda s_,a:a+3*(s_//2)
def ex1(s_,a,z): return (s_%2)+2*(bin(z&((1<<(md(s_,a)+s_%2))-1)).count('1')%2)
def colQ(i,j,a,b,z):
    t,sg_=word(i,j); out={}
    for x in range(16):
        e=ex1(t[x],b,z); z1=z^(1<<md(t[x],b)); e+=ex1(x,a,z1); z2=z1^(1<<md(x,a))
        e+=0 if sg_[x]==1 else 2
        c=(e+Om(z)-Om(z2))%4; k=out.setdefault(z2,[0,0]); k[c%2]+=1 if c<2 else -1
    return {k:tuple(v) for k,v in out.items() if v!=[0,0]}
def tables1(i,j,a,b):
    """one block: T[k] = (unit, rows)"""
    res=[]
    for blk in range(4):
        R={}
        for k in range(7):
            M=[[] for _ in Ns[k]]; vals=set()
            for q,t in enumerate(Ns[k]):
                tt=[0]*8; tt[2*blk],tt[2*blk+1]=t
                for z2,(re,im) in colQ(i,j,a,b,mk(tt)).items():
                    r=st(z2)
                    if any(r[x] for x in range(8) if x//2!=blk): continue
                    assert not(re and im); vals.add(0 if re else 1); M[Ns[k].index((r[2*blk],r[2*blk+1]))].append((q,re or im))
            assert len(vals)<=1; R[k]=(vals.pop() if vals else 0,[sorted(z) for z in M])
        res.append(R)
    assert all(x==res[0] for x in res); return res[0]
def tables2(i,j,a,b):
    """two blocks: T[k,k'] rows r=(r1,r2) in S_k'^2 : [(q,u,v)], source q in S_k^2"""
    res=[]
    for h in range(2):
        R={}
        for k in range(7):
            for q1,t1 in enumerate(Ns[k]):
                for q2,t2 in enumerate(Ns[k]):
                    tt=[0]*8; tt[4*h],tt[4*h+1]=t1; tt[4*h+2],tt[4*h+3]=t2
                    for z2,(re,im) in colQ(i,j,a,b,mk(tt)).items():
                        r=st(z2)
                        if any(r[x] for x in range(8) if x//4!=h): continue
                        o=[bin(r[4*h+2*x]).count('1')+bin(r[4*h+2*x+1]).count('1') for x in range(2)]
                        assert o[0]==o[1] and abs(o[0]-k)==1; assert not(re and im)
                        n=len(Ns[o[0]]); r1=Ns[o[0]].index((r[4*h],r[4*h+1])); r2=Ns[o[0]].index((r[4*h+2],r[4*h+3]))
                        R.setdefault((k,o[0]),{}).setdefault(r1*n+r2,[]).append((q1*len(Ns[k])+q2,0 if re else 1,re or im))
        res.append(R)
    assert res[0]==res[1]; return res[0]

import scipy.sparse as ss, functools, json
T1=functools.lru_cache(None)(tables1); T2=functools.lru_cache(None)(tables2)
def ap1(i,j,a,b,v):
    """one-block operator; returns (units, arrays)"""
    T=T1(i,j,a,b); out={}; un={}
    for k in range(7):
        M=np.zeros((len(Ns[k]),)*2,dtype=np.int64)
        for r,row in enumerate(T[k][1]):
            for q,x in row: M[r,q]=x
        out[k]=opk(M,v[k]); un[k]=T[k][0]
    return un,out
def units(i,j,a,b): return {k:T1(i,j,a,b)[k][0] for k in range(7)}
def mat2(i,j,a,b,k,k2):
    n=len(Ns[k])**2;n2=len(Ns[k2])**2; I=[];J=[];V=[]
    for r,row in T2(i,j,a,b).get((k,k2),{}).items():
        for q,u,x in row: I.append(r);J.append(q);V.append(x)
    return ss.csr_matrix((np.array(V,dtype=np.int64),(I,J)),shape=(n2,n))
def two(ops,v):
    """sum c*Q(i,j;a,b) on two blocks: output {k: array (h in S_(k+1)^2, l in S_k^2)} = X + Y"""
    out={}
    for k in range(6):
        n=len(Ns[k])**2;n1=len(Ns[k+1])**2
        up=sum(c*mat2(*o,k,k+1) for c,o in ops); dn=sum(c*mat2(*o,k+1,k) for c,o in ops)
        out[k]=(up@v[k].reshape(n,n),(dn@v[k+1].reshape(n1,n1).T).T)
    return out
def dt(u,v): return dotx(u,v)
def dt2(O,P,omit=None):
    t=0
    for k in range(6):
        f=lambda x:(x[0]+x[1]).ravel()
        a,b=f(O[k]),f(P[k]); M=1<<30
        t+=dotx({**{j:np.zeros(1,dtype=np.int64) for j in range(7)},0:a},{**{j:np.zeros(1,dtype=np.int64) for j in range(7)},0:b})
    return 2*t

class Pt:
    """tau, beta of two cores at an integer point, in units cN cN / 8072064."""
    def __init__(s,X,CD=None):
        s.X=X; s.C,s.D,_=CD or point(X); s.memo={}
    def m(s,key,f):
        if key not in s.memo: s.memo[key]=f()
        return s.memo[key]
    def S(s,P,d,c): return s.m(('S',P,d,c),lambda:(units(AX[d],AX[c],0,0),lc(*[(1,ap1(AX[d],AX[c],e,e,s.C[P])[1]) for e in range(3)])))
    def J(s,P,c,d): return s.m(('J',P,c,d),lambda:ap1(0,0,c,d,s.C[P]))
    def B(s,P,i,c):
        """array of 'lead' B_(sp i,c)(sigma) P"""
        def f():
            u0=None; terms=[]
            for a in range(3):
                if s.X[a] and not (a==i and a==c):
                    u,v=ap1(AX[a],AX[i],a,c,s.C[P]); assert u0 in (None,u); u0=u; terms.append((s.X[a],v))
            return (u0,lc(*terms)) if terms else None
        return s.m(('B',P,i,c),f)
    def sp(s,P,a): return s.m(('Sp',P,a),lambda:two([(1,(1,AX[a],c,c)) for c in range(3)],s.C[P]))
    def bsp(s,P,a): return s.m(('Bp',P,a),lambda:two([(s.X[c],(AX[c],1,c,a)) for c in range(3) if s.X[c]],s.C[P]))
    def rd(s,A,B):   # dot with unit check
        if A is None or B is None: return 0
        assert A[0]==B[0],(A[0],B[0]); return dt(A[1],B[1])
    def tau_beta(s,P,Q,parts=None):
        X=s.X; zero=[a for a in range(3) if not X[a]]; nz=[a for a in range(3) if X[a]]; ne=6+len(zero); r0={k:0 for k in range(7)}
        t=F(0);b=F(0); h=F(-1,2)
        for a in range(3):
            mu=ne if a in zero else 1
            t+=mu*dt(s.D[P][a],s.D[Q][a]); b+=h*mu*s.rd(s.B(P,a,a),(r0,s.D[Q][a]))
        for a in nz:
            if zero:
                d=zero[0]; g=1 if d<a else -1
                S=lambda R:s.S(R,min(d,a),max(d,a))
                t+=ne*F(s.rd(S(P),S(Q)),64*X[a]**2); b+=h*ne*g*F(s.rd(s.B(P,d,a),S(Q)),8*X[a])
            else:
                t+=6*F(dt2(s.sp(P,a),s.sp(Q,a)),64*X[a]**2); b+=h*6*F(dt2(s.bsp(P,a),s.sp(Q,a)),8*X[a])
            for c in zero:   # direction (sp a, colour c)
                J=lambda R:s.J(R,a,c); t+=F(s.rd(J(P),J(Q)),4*X[a]**2); b+=h*F(-s.rd(s.B(P,a,c),J(Q)),2*X[a])
        for d in nz:
            for c in nz:
                if d>=c: continue
                x,y=X[d],X[c]
                SP,SQ,JP,JQ=s.S(P,d,c),s.S(Q,d,c),s.J(P,c,d),s.J(Q,c,d)
                if x!=y:
                    D=y*y-x*x
                    comb=lambda A,B,u,v:(A[0],lc((u,A[1]),(v,B[1])))
                    for e,u,v in (((d,c),y,-4*x),((c,d),x,-4*y)):   # 8*Delta*d_e
                        A_,B_=comb(SP,JP,u,v),comb(SQ,JQ,u,v)
                        t+=F(s.rd(A_,B_),64*D*D); b+=h*F(s.rd(s.B(P,*e),B_),8*D)
                else:
                    Dm=lambda R:lc((1,s.D[R][c]),(-1,s.D[R][d]))
                    t+=F(1,2)*(dt(Dm(P),Dm(Q))+F(s.rd(SP,SQ),64*x*x))
                    B1,B2=s.B(P,c,c),s.B(P,d,d); B3,B4=s.B(P,d,c),s.B(P,c,d)
                    b+=h*F(1,2)*(s.rd((r0,lc((1,B1[1]),(-1,B2[1]))),(r0,Dm(Q)))+F(s.rd((B3[0],lc((1,B3[1]),(-1,B4[1]))),SQ),8*x))
        return t,b
z0={'S':F(1),'Phi':F(8),'H3':F(-416,55)}
def fac(k,l):
    n=k[1]+l[1]-(k[0]!='S')-(l[0]!='S'); return z0[k[0]]*z0[l[0]]*F(2)**(n//2)/8072064
TAB=A_HERE.parent/'checks/core_tables.json'
def tabs(): return {(t['family'],tuple(t['pair'][0]),tuple(t['pair'][1])):{tuple(map(int,k.split(','))):F(c) for k,c in t['coefficients'].items()} for t in json.load(open(TAB))}
def pval(t,X):
    a,b,c=inv(X); return sum(v*a**e[0]*b**e[1]*c**e[2] for e,v in t.items())
