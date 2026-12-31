"""Fits the 31+31+35 core tables to the values (overdetermined; the systems must be consistent) and writes them into lean/DirTables.lean (--write)."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
D_HERE=Path(__file__).resolve().parent; sys.path.insert(0,str(D_HERE.parents[1]/'zero-modes-claude-mixed-20261230/tools')); sys.path.insert(0,str(D_HERE))
D_LEAN=D_HERE.parent/'lean'; D_CHECKS=D_HERE.parent/'checks'
from dir_plan import *
from fractions import Fraction as F
import functools
D=json.load(open(D_CHECKS/'directional_values.json')); N0=8072064
def sq2(e): assert e%2==0; return F(2)**(e//2)
kap={'S':(F(1),0),'Phi':(F(8),-1),'H3':(F(-416,55),-1)}
def cq(a,b):
    k,e=kap[a[0]]; l,f=kap[b[0]]; return k*l*sq2(a[1]+b[1]+e+f)
def cq2(a,b): # cq * sqrt2 (odd total)
    k,e=kap[a[0]]; l,f=kap[b[0]]; return k*l*sq2(a[1]+b[1]+e+f+1)
def solve(M,y):
    n=len(M[0]); A=[list(map(F,r))+[F(v)] for r,v in zip(M,y)]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(A)) if A[i][c]!=0),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; q=A[r][c]; A[r]=[x/q for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0:
                q=A[i][c]; A[i]=[x-q*w for x,w in zip(A[i],A[r])]
        piv.append(c); r+=1
    assert len(piv)==n,(len(piv),n); assert all(A[i][n]==0 for i in range(r,len(A))),'inconsistent'
    return [A[i][n] for i in range(n)]
def basis(m): # rows ((s,u,v),p)
    inv=lambda n:[(n-3*c-2*b,b,c) for c in range(n//3+1) for b in range((n-3*c)//2+1)]
    return [(e,1) for e in inv(m-1)]+([(e,2) for e in inv(m-2)] if m>=2 else [])+([((e[0],e[1],e[2]+1),0) for e in inv(m-3)] if m>=3 else [])
def bv(B,X,j): return em(B[0],X)*X[j]**(2*B[1])
YS=[(1,0,0),(0,1,1),(1,1,1),(1,1,2),(0,1,2),(0,1,3),(1,1,3),(1,2,2),(1,2,3),(0,2,3),(1,1,4),(1,3,3),(2,2,3),(1,2,4),(0,1,4),(0,2,5),(1,1,5),(1,2,5),(2,3,4)]
def fitM(vals,m,trv):
    B=basis(m); M=[];y=[]
    for X in YS:
        M.append([sum(bv(b,X,j) for j in range(3)) for b in B]); y.append(trv(X))
    for (X,j),v in vals.items(): M.append([bv(b,X,j) for b in B]); y.append(v)
    c=solve(M,y); return [(b[0],b[1],q) for b,q in zip(B,c) if q!=0]
mix=json.load(open(D_HERE.parents[1]/'zero-modes-claude-mixed-20261230/checks/mixed_polynomials.json'))
PS=[(1,0,0),(0,1,1),(1,1,1),(0,1,2),(1,1,2),(0,1,3),(1,2,2),(1,1,3),(0,2,3)]
@functools.cache
def sv(X):
    z=Z(X); v=w1; o=[v]
    for p in range(6): v=op(z,v); o.append(v)
    return [dotx(o[p//2],o[p-p//2]) for p in range(13)]
def SSs(t):
    c=solve([[em(e,X) for e in idx(t//2)] for X in PS],[F(2)**(t//2)*sv(X)[t]/8072064 for X in PS]); return [(e,q) for e,q in zip(idx(t//2),c) if q]
if __name__=='__main__':
    for a,b in PAIR:
        m=(deg(a)+deg(b))//2; assert len(basis(m))==len(pl(m)) or print(m,len(basis(m)),len(pl(m)))
    TT={};NN={};VV={}
    def mass(a,b):
        x,y=nm(a)[0],nm(b)[0]; k=x+y; k=k if k in('SS','SP','SH','PP','PH','HH') else y+x
        return [(tuple(e),F(q)) for e,q in mix[f'{k}_{a[1]+b[1]}']] if f'{k}_{a[1]+b[1]}' in mix else SSs(a[1]+b[1])
    for a,b in PAIR:
        m=(deg(a)+deg(b))//2
        ev=EV+([((1,2,4),0),((1,2,4),1),((1,3,3),0)] if m==8 else [])
        v={(X,j):X[j]*-2*cq(a,b)*D['T'][f'{X}|{j}|{nm(a)}|{nm(b)}']/N0 for X,j in ev}
        TT[a,b]=fitM(v,m+1,lambda X:0)
        v={(X,j):X[j]*cq(a,b)*D['N'][f'{X}|{j}|{nm(a)}|{nm(b)}']/N0 for X,j in EV}
        ms=mass(a,b); NN[a,b]=fitM(v,m,lambda X:deg(b)*sum(q*em(e,X) for e,q in ms))
    PT=[(1,0,0),(0,1,1),(1,1,1),(0,1,2),(1,1,2),(0,1,3),(1,2,2),(1,1,3),(0,2,3),(1,2,3),(2,2,3),(1,1,4)]
    for a in EVN:
        for b in ODD:
            M=(deg(a)+deg(b)+3)//2; c=solve([[em(t,X) for t in idx(M)] for X in PT],[2*cq2(a,b)*D['V'][f'{X}|{nm(a)}|{nm(b)}']/N0 for X in PT])
            VV[a,b]=[(t,q) for t,q in zip(idx(M),c) if q!=0]
    fam={'S':'.S','Phi':'.Phi','H3':'.H3'}
    c=lambda a:f'({fam[a[0]]}, {a[1]})'
    q=lambda x:str(x.numerator) if x.denominator==1 else f'{x.numerator} / {x.denominator}'
    L=[]
    for nme,T,doc in (('nuT',NN,"`σ₀ Re⟪a, ∂_(8,0) b⟫` for 31 pairs."),('tT',TT,"`σ₀ Re⟪a, B_(8,0) b⟫` for 31 pairs.")):
        L.append(f'/-- {doc} -/\ndef {nme} : Co2 → Co2 → List MRow')
        for a,b in PAIR: L.append(f'  | {c(a)}, {c(b)} => ['+', '.join(f'({e}, {p}, {q(x)})' for e,p,x in T[a,b])+']')
        L.append('  | _, _ => []')
    L.append('/-- `Re⟪a, V b⟫ / √2` for 35 pairs. -/\ndef vT : Co2 → Co2 → Poly')
    for a in EVN:
        for b in ODD: L.append(f'  | {c(a)}, {c(b)} => ['+', '.join(f'({e}, {q(x/2)})' for e,x in VV[a,b])+']')
    L.append('  | _, _ => []')
    L.append('/-- The 31 pairs. -/\ndef prs : List (Co2 × Co2) := ['+', '.join(f'({c(a)}, {c(b)})' for a,b in PAIR)+']')
    L.append('def odd7 : List Co2 := ['+', '.join(map(c,ODD))+']\ndef even5 : List Co2 := ['+', '.join(map(c,EVN))+']')
    s=(D_LEAN/'DirTables.lean').read_text(); i=s.index('/-- `σ₀ Re⟪a, ∂_(8,0) b⟫`'); j=s.index('\ndef sclR')
    new=s[:i]+'\n'.join(L)+'\n'+s[j:]
    if '--write' in sys.argv: (D_LEAN/'DirTables.lean').write_text(new)
    print('tables equal to DirTables.lean:',new==s)
