import numpy as np
import sympy as sp
from itertools import product
from math import sqrt
from functools import reduce
from collections import defaultdict
from fractions import Fraction
# Independent integer geometry, including off-diagonal fixture.
fixtures=[(3,[[0]*8,[0]*8]),(3,[[1,0,0,0,0,0,0,0],[0,2,0,0,0,0,0,0]]),(5,[[1,2,0,0,0,0,0,0],[2,0,1,0,0,0,0,0]]),(3,[[3,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0]])]
for r,ys in fixtures:
 Y=sp.Matrix(ys);M=(r*sp.eye(2)).row_join(-Y).col_join((-Y.T).row_join(r*sp.eye(8)))
 j=r**6*(r*r*sp.eye(2)-Y*Y.T).det();assert M.det()==j and (M.T*M).det()==j*j
 print('geometry',r,j)
# Exact coordinate derivative tests with skew frame connections, triangular shear.
r=5;Y=sp.Matrix(fixtures[2][1]);M=(r*sp.eye(2)).row_join(-Y).col_join((-Y.T).row_join(r*sp.eye(8)))
S=sp.zeros(16,10)
for i in range(10):
 A=sp.Matrix([[0,i+1],[-(i+1),0]]);B=sp.zeros(8);B[i%8,(i+1)%8]=1;B[(i+1)%8,i%8]=-1
 C=A*Y-Y*B
 S[:,i]=sp.Matrix(list(C))
L=sp.eye(27);L[1:17,17:27]=S;L[17:27,17:27]=M
metric=L.T*L;inv=metric.inv();pred=sp.diag(1,sp.eye(16),sp.zeros(10));D=sp.zeros(10,27);D[:,1:17]=-S.T;D[:,17:27]=sp.eye(10)
assert inv==pred+D.T*M.inv()**2*D
assert L.det()==M.det()
print('27D shear inverse metric PASS')
# derivative of log Jacobian at exact non-diagonal fixture
r=sp.symbols('r'); ys=sp.symbols('y:16');Y=sp.Matrix(2,8,ys);C=r*r*sp.eye(2)-Y*Y.T;det=r**6*C.det();subs=dict(zip(ys,list(sp.Matrix(fixtures[2][1]))));subs[r]=5
Cn=C.subs(subs);Yn=Y.subs(subs)
assert (sp.diff(det,r)/det).subs(subs)==sp.Rational(6,5)+10*sp.trace(Cn.inv())
want=-2*Cn.inv()*Yn
assert all((sp.diff(det,y)/det).subs(subs)==v for y,v in zip(ys,list(want)))
print('17 log-J derivative identities PASS')
# Rebuild Gamma9 from Pauli words, independently implement CAR on polarized Fock.
J=np.array([[0,1],[-1,0]]);X=np.array([[0,1],[1,0]]);Z=np.diag([1,-1]);I=np.eye(2,dtype=int)
G=[reduce(np.kron,[dict(J=J,X=X,Z=Z,I=I)[x] for x in w]) for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']]
for i,j in product(range(9),repeat=2): assert np.array_equal(G[i]@G[j]+G[j]@G[i],2*(i==j)*np.eye(16,dtype=int))
def apply_t(mask,color,alpha):
 k=alpha if color<2 else 16+alpha//2
 phase=color if color<2 else alpha%2
 occupied=bool(mask&(1<<k));sg=(-1)**((mask&((1<<k)-1)).bit_count())
 return mask^(1<<k),sg*((-1j if occupied else 1j) if phase else 1)
def action(mask,a,i):
 ans=defaultdict(complex)
 for al,be in zip(*np.nonzero(G[i])):
  m,x=apply_t(mask,(a+2)%3,int(be));m,y=apply_t(m,(a+1)%3,int(al));ans[m]+=1j*int(G[i][al,be])*x*y
 return {m:x for m,x in ans.items() if x}
occ0=255<<8
vac_masks=[occ0|(m<<16) for m in range(256)]
checks=0; gram_checks=0
for a,i in product(range(2),range(8)):
 seen=set()
 for mask in vac_masks:
  out=action(mask,a,i)
  assert len(out)==16
  assert all((m&255).bit_count()+8-((m>>8)&255).bit_count()==1 for m in out)
  assert sum(abs(x)**2 for x in out.values())==16
  # all output supports disjoint within this component => full spectator compression scalar
  assert not seen.intersection(out)
  seen.update(out);checks+=1
 gram_checks+=1
print('selection',checks,'entire spectator Gram components',gram_checks)
# Gaussian Wick control: polynomial V4 expectation for 2x8 independent Gaussian, unit variance.
# Use homogeneity and independent moments, plus direct weighted moment for all 16 coordinates.
def moments(n): return 0 if n%2 else (1 if n==0 else int(sp.factorial2(n-1)))
pol={}
for i in range(8):
 for j in range(i+1,8):
  for terms,c in [([i,i,8+j,8+j],1),([j,j,8+i,8+i],1),([i,j,8+i,8+j],-2)]:
   k=tuple(terms.count(a) for a in range(16));pol[k]=pol.get(k,0)+c
def avg(shift): return sum(c*reduce(lambda a,b:a*b,[moments(k[i]+shift[i]) for i in range(16)],1) for k,c in pol.items())
assert avg([0]*16)==56
for i,j in product(range(16),repeat=2):
 shift=[0]*16;shift[i]+=1;shift[j]+=1
 assert avg(shift)==(70 if i==j else 0)
print('Gaussian quartic expectation',56,'weighted matrix 256/256')
w=sp.sqrt(2);e=sp.symbols('e',positive=True); variance=1/(2*w)
V4=56*variance**2;V1sq=16*8*variance
N1=sp.simplify(V1sq/(4*w**2));quart1=sp.simplify(N1*70*variance**2)
assert V4==7 and N1==4*sp.sqrt(2) and quart1==35*sp.sqrt(2)
print('normalized corrected Rayleigh:',(-9*e**2+quart1*e**4)/(1+N1*e**2))
