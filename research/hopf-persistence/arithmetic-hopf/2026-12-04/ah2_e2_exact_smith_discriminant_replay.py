import random, math, collections
import sympy as s
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form
from sympy.polys.domains import ZZ
I=s.eye(2); X=s.Matrix([[0,1],[1,0]]); Z=s.diag(1,-1); J=s.Matrix([[0,1],[-1,0]])
D=dict(I=I,X=X,Z=Z,J=J)
A=[s.kronecker_product(*(D[c] for c in w))[:8,8:] for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII']]
def val(n):
    n=abs(int(n)); assert n
    return (n & -n).bit_length()-1
rng=random.Random(20261204); counts=collections.Counter(); examples={}; mixed=0
for e in [2,3,4,5,6,8,10,12]:
    k=2**e
    for trial in range(32):
        typ=trial%2
        while True:
            p=[rng.randrange(-k,k+1) for _ in range(8)]
            if typ==0: p=[v|1 for v in p]
            else: p=[(v|1) if i in (0,1,2,4) else (v&~1) for i,v in enumerate(p)]
            q0=-sum(x*x for x in p[1:]); roots=[1,3,5,7] if q0%8==1 else []
            for j in range(3,e+1):
                roots=[u for a in roots for u in (a,a+2**j) if (u*u-q0)%2**(j+1)==0]
            if roots: p[0]=rng.choice(roots)+rng.choice([-2,0,2])*k; break
        q=sum(x*x for x in p); t=val(q); assert t>e
        M=sum((a*v for a,v in zip(A,p)),s.zeros(8)); S=smith_normal_form(M,domain=ZZ); ex=sorted(val(S[i,i]) for i in range(8)); r=ex.count(0)
        assert ex==[0]*r+[1]*(4-r)+[t-1]*(4-r)+[t]*r
        H=hermite_normal_form(M.T.row_join(k*s.eye(8))); B=k*H.T.inv(); assert all(x.q==1 for x in B)
        c=k//2; G=B.T*B/c; assert all(x.q==1 for x in G) and all(G[i,i]%2==0 for i in range(8)); assert G.det()==2**(2*r)
        Gi=G.inv(); assert all((2*x).q==1 for x in Gi) and all(Gi[i,i].q==1 for i in range(8))
        counts[e,r]+=1; examples.setdefault(r,(p,e,t,ex))
        if trial<8:
            m=[3,5,9,15][trial%4]
            if math.gcd(m,*p)==1:
                km=k*m; cm=c*m*m//math.gcd(m,q)
                Hm=hermite_normal_form(M.T.row_join(km*s.eye(8))); Bm=km*Hm.T.inv()
                Gm=Bm.T*Bm/cm; Gmi=Gm.inv()
                assert all(x.q==1 for x in Gm) and all(Gm[i,i]%2==0 for i in range(8))
                assert Gm.det()==2**(2*r) and all((2*x).q==1 for x in Gmi) and all(Gmi[i,i].q==1 for i in range(8))
                mixed+=1
print('counts',sorted(counts.items())); print('examples',examples); print('total',sum(counts.values())); print('mixed',mixed)
