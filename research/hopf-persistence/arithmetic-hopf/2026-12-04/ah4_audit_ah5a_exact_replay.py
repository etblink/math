# Independent AH4 audit / AH5-A exact replay; Python 3 + SymPy
from itertools import combinations,product
from math import gcd,prod
import random
import sympy as s
from sympy.matrices.normalforms import hermite_normal_form
I=s.eye(2); J=s.Matrix([[0,1],[-1,0]]); X=s.Matrix([[0,1],[1,0]]); Z=s.diag(1,-1)
letters=dict(I=I,J=J,X=X,Z=Z)
G=[s.kronecker_product(*(letters[c] for c in w)) for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']]
A=[M[:8,8:] for M in G[:8]]
count=0
for i,j in product(range(9),repeat=2):
 assert G[i]*G[j]+G[j]*G[i]==(2*s.eye(16) if i==j else s.zeros(16));count+=1
for i,j in combinations(range(9),2):
 U=s.eye(16)+G[i]*G[j];assert U.T*U==2*s.eye(16);count+=1
 for k in range(9):
  target=G[j] if k==i else -G[i] if k==j else G[k]
  assert U.T*G[k]*U==2*target;count+=1
print('Clifford and quarter-turn covariance',count)
def v2(n):return (n&-n).bit_length()-1
rng=random.Random(2026120401); kinds={}
for k in [1,2,3,4,5,6,8,12,16,32,64,128,256,768,1024]:
 for typ in range(4):
  for trial in range(3):
   while True:
    p=[rng.randrange(-k,k+1) for _ in range(8)]
    if typ==1:p=[a|1 for a in p]
    if typ==2:p=[(a|1) if i in (0,1,2,4) else (a&~1) for i,a in enumerate(p)]
    if typ==3:p=[(a|1) if i in (4,5,6,7) else (a&~1) for i,a in enumerate(p)]
    q=sum(a*a for a in p)
    if q and gcd(k,*p)==1:break
   M=sum((a*m for a,m in zip(p,A)),s.zeros(8))
   H=hermite_normal_form(M.T.row_join(k*s.eye(8))); B=k*H.T.inv(); Gm=B.T*B
   c=gcd(*map(int,Gm)); N=Gm/c; det=int(N.det()); even=all(N[i,i]%2==0 for i in range(8))
   nums=[2*k*a for a in p]+[q-k*k];den=q+k*k;d=gcd(den,*nums);h=den//d;mask=[(a//d)%2 for a in nums[:8]];w=sum(mask)
   xor=0
   for a,label in zip(mask,[1,3,6,2,4,7,5,0]):
    if a:xor^=label
   name='Z8' if w==0 or w%2 else 'D8' if w==8 else 'D4D4' if xor==0 else 'E8'
   expected={'Z8':(1,False),'D8':(4,True),'D4D4':(16,True),'E8':(1,True)}[name]
   assert (det,even)==expected,(k,p,name,det,even)
   assert s.Rational(den*c,k*k)==h*(2 if w%2 or name=='E8' else 1)
   if even:
    inv=N.inv();assert all((2*x).q==1 for x in inv) and all(inv[i,i].q==1 for i in range(8))
   kinds[name]=kinds.get(name,0)+1
print('independent HNF',sum(kinds.values()),kinds)
planes=[]; others=[];labels=[1,3,6,2,4,7,5,0]
for inds in combinations(range(8),4):
 xor=0
 for i in inds:xor^=labels[i]
 (planes if xor==0 else others).append(inds)
for _ in range(100):
 while True:
  a=[rng.randrange(-8,9) for _ in range(9)];u=[rng.randrange(-8,9) for _ in range(3)]
  if any(a) and any(u):break
 X=s.Matrix(u)*s.Matrix([a]); norm=sum(x*x for x in a)
 P=(X.T*X)/(sum(x*x for x in u)*norm)
 assert P*P==P and P.trace()==1
 H=sum(4*prod(a[i]**2 for i in ix) for ix in planes)-sum(prod(a[i]**2 for i in ix) for ix in others)
 Hp=sum(4*prod(P[i,i] for i in ix) for ix in planes)-sum(prod(P[i,i] for i in ix) for ix in others)
 assert Hp==s.Rational(H,norm**4)
 U=s.Matrix([[0,-1,0],[1,0,0],[0,0,1]]);Y=U*X
 assert Y.T*Y==X.T*X
print('exact projector-polynomial examples',100)
from fractions import Fraction as F
bound=F(73,10)*(F(114,100)**2-1-F(17,100))
assert bound<1
print('tail bound',bound,float(bound))
