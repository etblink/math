"""Exploratory exact HNF probe, NOT a lattice isometry or AH2 certificate.
Original BFSS gamma upper-right blocks from pinned source word list.
Run with Python 3 + SymPy. Fixed seed and parameter order match the pilot.
"""
import sympy as s
import math, random, collections
from sympy.matrices.normalforms import hermite_normal_form

I=s.eye(2); X=s.Matrix([[0,1],[1,0]]); Z=s.diag(1,-1); J=s.Matrix([[0,1],[-1,0]])
letters=dict(I=I,X=X,Z=Z,J=J)
def word(w): return s.kronecker_product(*(letters[c] for c in w))
As=[word(w)[:8,8:] for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII']]
def basis(p,k):
    A=sum((a*x for a,x in zip(As,p)),s.zeros(8))
    H=hermite_normal_form(A.T.row_join(k*s.eye(8)))
    B=k*H.T.inv()
    assert all(x.q==1 for x in B)
    return B
def typ(B):
    G=B.T*B
    c=math.gcd(*map(int,G))
    G=G/c
    return (int(G.det()),all(G[i,i]%2==0 for i in range(8)),c)
if __name__=='__main__':
    rng=random.Random(4122026)
    ct=collections.Counter()
    ex={}
    for k in [2,4,8,16,32,64,3,9,6,12,24,48,60]:
        for i in range(80):
            p=[rng.randrange(-k,k+1) for _ in range(8)]
            if math.gcd(k,*p)!=1: continue
            B=basis(p,k)
            det,even,c=typ(B)
            ct[k,det,even]+=1
            ex.setdefault((det,even),(p,k,c,B.tolist()))
    print(ct)
    print(ex)
