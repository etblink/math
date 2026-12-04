# AH4 exact HNF scale and height replay. Python 3 + SymPy.
import random, math, collections
import sympy as s
from sympy.matrices.normalforms import hermite_normal_form
I=s.eye(2); X=s.Matrix([[0,1],[1,0]]); Z=s.diag(1,-1); J=s.Matrix([[0,1],[-1,0]])
D=dict(I=I,X=X,Z=Z,J=J)
A={1:[s.eye(1)],2:[I,J],4:[s.kronecker_product(*(D[c] for c in w)) for w in ['II','JI','ZJ','XJ']],8:[s.kronecker_product(*(D[c] for c in w))[:8,8:] for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII']]}
def val(n): return (n & -n).bit_length()-1
def rank2(M):
    a=[sum((int(x)%2)<<j for j,x in enumerate(M.row(i))) for i in range(M.rows)]; piv={}
    for x in a:
        while x:
            j=x.bit_length()-1
            if j in piv: x^=piv[j]
            else: piv[j]=x; break
    return len(piv)
rng=random.Random(120412); counts=collections.Counter(); checks=0
for d,blocks in A.items():
 for k in [1,2,3,4,6,8,12,16,24,32,64,128]:
  for i in range(8):
   while True:
    p=[rng.randint(-k-3,k+3) for j in range(d)]; q=sum(x*x for x in p)
    if q and math.gcd(k,*p)==1: break
   M=sum((a*v for a,v in zip(blocks,p)),s.zeros(d)); e=val(k); t=val(q); r=rank2(M)
   c=k*k//math.gcd(k,q); name=f'Z{d}'; determinant=1; even=False
   if e and t>e:
    if d==8 and r==4: name='E8'; even=True
    else:
     c//=2; name={(4,1):'D4',(8,1):'D8',(8,2):'D4D4'}[d,r]; determinant=2**(2*r); even=True
   H=hermite_normal_form(M.T.row_join(k*s.eye(d))); B=k*H.T.inv(); G=B.T*B/c
   assert all(x.q==1 for x in G) and G.det()==determinant and all(G[j,j]%2==0 for j in range(d))==even,(d,p,k,G,name)
   assert math.gcd(*map(int,G))==1
   assert all(x.q==1 for x in B) and all(int(x)%k==0 for x in M*B)
   den=q+k*k; nums=[2*k*x for x in p]+[q-k*k]; height=den//math.gcd(den,*nums); lam=s.Rational(den*c,k*k)
   assert lam==height*(2 if (not e and t==0) or name=='E8' else 1),(d,p,k,lam,height,name)
   checks+=1; counts[name]+=1
print(checks,dict(counts))
# Deliberate fixed masks, including rank-one case absent from random sample.
for p,expected in [([1]*8,'D8'),([1,1,1,0,1,0,0,0],'D4D4'),([0,0,0,0,1,1,1,1],'E8')]:
 for k in [2,6,10,14,22,26]:
  q=sum(x*x for x in p); M=sum((a*v for a,v in zip(A[8],p)),s.zeros(8)); r=rank2(M); c=k*k//math.gcd(k,q)//(2 if r<4 else 1)
  H=hermite_normal_form(M.T.row_join(k*s.eye(8))); B=k*H.T.inv(); G=B.T*B/c
  assert all(x.q==1 for x in G) and all(G[i,i]%2==0 for i in range(8)) and G.det()==(1 if r==4 else 2**(2*r))
  assert math.gcd(*map(int,G))==1
  den=q+k*k; nums=[2*k*x for x in p]+[q-k*k]; height=den//math.gcd(den,*nums)
  assert s.Rational(den*c,k*k)==height*(2 if r==4 else 1)
  counts[expected]+=1; checks+=1
print('with fixed masks',checks,dict(counts))
