"""Exact symbolic Clifford controls for the original weighted charge decomposition.
No Fock or reconstructed-kernel data. Normalized t generators square to 1.
Monomials are sorted bosonic-coordinate tuples and ordered Clifford bitmasks.
"""
import itertools as it,json
from collections import defaultdict
from functools import lru_cache
import numpy as np
p={'I':np.eye(2,dtype=int),'X':np.array([[0,1],[1,0]]),'Z':np.diag([1,-1]),'J':np.array([[0,1],[-1,0]])};g=[]
for word in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']:
 a=np.ones((1,1),int)
 for c in word:a=np.kron(a,p[c])
 g.append(a)
G={(j,k):g[j]@g[k] for j,k in it.product(range(9),repeat=2)}
P=list(it.product(range(3),range(9)));idx={d:i for i,d in enumerate(P)}
def t(a,b):return 1<<(16*a+b)
@lru_cache(None)
def cliff(a,b):
 c=a;s=1
 while c:
  bit=c&-c;c-=bit
  if (b&(bit-1)).bit_count()%2:s=-s
 return a^b,s
# Dict key (tuple of boson variable indices, Clifford mask), complex integer coefficient
# i is represented by Gaussian integer complex; all magnitudes here far below 2^53.
# Instead use integral real parts except CV and Z: divide out explicit i in both.
def add(o,k,c):
 o[k]=o.get(k,0)+c
 if not o[k]:del o[k]
def mul(A,B):
 out={}
 for (x,a),c in A.items():
  for (y,b),d in B.items():
   k,s=cliff(a,b);add(out,(tuple(sorted(x+y)),k),c*d*s)
 return out
def accumulate(o,A,c=1):
 for k,v in A.items():add(o,k,c*v)
def adj(A):return {(x,m):v*(-1)**(m.bit_count()*(m.bit_count()-1)//2) for (x,m),v in A.items()}
def variable(a,j):return idx[a,j]
T={}
for alpha,(a,i) in it.product(range(16),P):
 T[alpha,a,i]={((),t(a,b)):int(g[i][alpha,b]) for b in range(16) if g[i][alpha,b]}
B={}
for alpha in range(16):
 q={}
 for j,k in it.combinations(range(9),2):
  for a in range(3):
   b,c=(a+1)%3,(a+2)%3
   for beta in range(16):
    z=int(G[j,k][alpha,beta]);
    if z:
     add(q,(tuple(sorted((variable(b,j),variable(c,k)))),t(a,beta)),z)
     add(q,(tuple(sorted((variable(c,j),variable(b,k)))),t(a,beta)),-z)
 B[alpha]=q
assert all(adj(b)==b for b in B.values())
A={}
for d,e in it.product(P,repeat=2):
 q={}
 for a in range(16):accumulate(q,mul(T[a,*d],T[a,*e]))
 A[d,e]=q
for d,e in it.product(P,repeat=2):
 q=A[d,e].copy();accumulate(q,A[e,d]);assert q==({((),0):32} if d==e else {}),(d,e,q)
# potential squared identity directly from all 16 literal normalized charges.
Bsq={}
for a in range(16):accumulate(Bsq,mul(B[a],B[a]))
u={}
for a,b in it.combinations(range(3),2):
 for j,k in it.combinations(range(9),2):
  c={(tuple(sorted((variable(a,j),variable(b,k)))),0):1,(tuple(sorted((variable(b,j),variable(a,k)))),0):-1}
  accumulate(u,mul(c,c),16)
assert Bsq==u
C={}
for d in P:
 q={}
 for a in range(16):accumulate(q,mul(T[a,*d],B[a]))
 assert adj(q)=={k:-v for k,v in q.items()};C[d]=q
# div C = 16 i Z where Z=i times the cyclic gamma contraction; hence -16 times the real bilinear.
div={}
for d,q in C.items():
 j=idx[d]
 for (x,m),v in q.items():
  if j in x:
   y=list(x);y.remove(j);add(div,(tuple(y),m),v*x.count(j))
Z={}
for a,i in P:
 for b,c in it.product(range(16),repeat=2):
  v=int(g[i][b,c]);m,s=cliff(t((a+1)%3,b),t((a+2)%3,c))
  if v:add(Z,((idx[a,i],),m),v*s)
assert div=={k:-16*v for k,v in Z.items()}
# Independent B2 crosswalk: A_de=bilinear(gamma_j gamma_i); d!=e.
for a,i in P:
 actual={};expected={}
 for c,j in P:
  if (c,j)==(a,i):continue
  for (x,m),v in A[(c,j),(a,i)].items():assert not x;add(actual,((idx[c,j],),m),v)
  for b,k in it.product(range(16),repeat=2):
   v=int(G[j,i][b,k]);m,s=cliff(t(c,b),t(a,k))
   if v:add(expected,((idx[c,j],),m),v*s)
 assert actual==expected
# CV/i = sum_d x_d C_d; archived insertion CV/sqrt(2) contains explicit i.
actual={};expected={}
for d,q in C.items():
 for (x,m),v in q.items():add(actual,(tuple(sorted((idx[d],)+x)),m),v)
for c,i in P:
 for j,k in it.combinations(range(9),2):
  for a in range(3):
   b,h=(a+1)%3,(a+2)%3;mat=g[i]@G[j,k]
   for beta,eta in zip(*np.nonzero(mat)):
    m,s=cliff(t(c,int(beta)),t(a,int(eta)));v=s*int(mat[beta,eta]);add(expected,(tuple(sorted((idx[c,i],idx[b,j],idx[h,k]))),m),v);add(expected,(tuple(sorted((idx[c,i],idx[h,j],idx[b,k]))),m),-v)
assert actual==expected
# Explicit detecting controls, not just algebraic equality by construction.
assert div!={k:16*v for k,v in Z.items()};assert actual!={k:-v for k,v in expected.items()};assert Bsq!={k:-v for k,v in u.items()}
print(json.dumps({'scope':'Exact coefficient comparison in abstract normalized Clifford algebra, not a new Lean proof or scalar-integral certification','kinetic_anticommutator_blocks':729,'potential_square_terms':len(Bsq),'mixed_skew_blocks':27,'divergence_terms':len(div),'B2_blocks':27,'CV_terms':len(actual),'negative_controls':3,'all_passed':True},indent=2))
