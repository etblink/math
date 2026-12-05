"""Independent small source-label and gauge-vector audit; no interacting diagonalization."""
import numpy as np
from itertools import product,permutations
from math import comb,sqrt
from functools import reduce
from fractions import Fraction as F
N=8; I=np.eye(N,dtype=complex); a=[]
for j in range(3):
 A=np.zeros((N,N),complex)
 for m in range(N):
  if m>>j&1:A[m^(1<<j),m]=(-1)**((m&((1<<j)-1)).bit_count())
 a.append(A)
t=np.array([[A+A.T,1j*(A.T-A)] for A in a]); c=(t[0]+1j*t[1])/2
W=np.diag([(-1)**((m&6).bit_count()) for m in range(N)])
assert np.array_equal(W@W,I)
U=np.zeros((N,N),complex)
for m in range(N):
 idx=[j for j in range(3) if m>>j&1]; out=[(1,0,2)[j] for j in idx]
 U[sum(1<<j for j in out),m]=(-1)**((1 in idx)+sum(out[i]>out[j] for i in range(len(out)) for j in range(i+1,len(out))))
for i,j in product(range(2),repeat=2):
 assert np.array_equal(W@c[i]@W,c[i].conj().T)
 assert np.array_equal(W@c[i].conj().T@c[j]@W,(i==j)*I-c[j].conj().T@c[i])
 assert np.array_equal(c[i]@c[j].conj().T+c[j].conj().T@c[i],(i==j)*I)
 assert np.array_equal(U@c[i]@U.T,-1j*c[i])
 assert np.array_equal(1j*t[0,i]@t[1,i],2*c[i].conj().T@c[i]-I)
 assert np.array_equal(W@t[2,i]@W,-t[2,i])
Fop=np.zeros((3,2,2,N,N),complex)
for k,i,j in product(range(3),range(2),range(2)):
 b,d=(k+1)%3,(k+2)%3
 Fop[k,i,j]=1j/2*(t[b,i]@t[d,j]+t[b,j]@t[d,i])
for i,j in product(range(2),repeat=2):
 assert np.array_equal(Fop[2,i,j],c[j].conj().T@c[i]+c[i].conj().T@c[j]-(i==j)*I)
count=0
for p in permutations(range(3)):
 for s in product([-1,1],repeat=3):
  R=np.zeros((3,3),int)
  for j in range(3):R[p[j],j]=s[j]
  if round(np.linalg.det(R))!=1:continue
  V=np.zeros((N,N),complex)
  for m in range(N):
   idx=[j for j in range(3) if m>>j&1]; out=[p[j] for j in idx]
   V[sum(1<<j for j in out),m]=np.prod([s[j] for j in idx],dtype=int)*(-1)**sum(out[i]>out[j] for i in range(len(out)) for j in range(i+1,len(out)))
  for k,i,j in product(range(3),range(2),range(2)):
   assert np.array_equal(V@Fop[k,i,j]@V.T,sum(R[l,k]*Fop[l,i,j] for l in range(3)))
   count+=1
print('gauge vector signed proper rotations:',count)
print('neutral counts')
for k in range(5):
 total=256*sum(comb(7+bp,bp)*comb(7+bm,bm)*comb(8,p)*comb(8,h) for bp,bm,p,h in product(range(k+1),repeat=4) if bp+bm+p+h==k and bp-bm+p-h==0)
 assert total==[256,0,65536,0,4194304][k];print(k,total)
J=np.array([[0,1],[-1,0]]); X=np.array([[0,1],[1,0]]); Z=np.diag([1,-1]); Id=np.eye(2,dtype=int)
G=[reduce(np.kron,[dict(J=J,X=X,Z=Z,I=Id)[x] for x in w]) for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']]
words=[(m,reduce(np.matmul,[G[j] for j in range(9) if m>>j&1],np.eye(16,dtype=int))) for m in range(512) if m.bit_count()<=4]
for n in range(9):
 biv=[G[i]@G[j] for i in range(9) for j in range(i+1,9) if n not in (i,j)]
 assert [m for m,A in words if all(np.array_equal(B@A,A@B) for B in biv)]==[0,1<<n]
e=F(1,128); bound=(7*e**2+76*e)/((1-e)*2*F(7,5));assert bound<F(1,4)
print('stabilizers 9/9; rational upper',bound,float(bound))
for r in [32,128]:
 e=r**(-1.5);b=(7*e*e+e*(64+8*sqrt(2)))/(2*sqrt(2)*(1-e));print(r,b,2*sqrt(b))
