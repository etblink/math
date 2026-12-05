"""HPC1A independent small CAR, KO, neutral counting and stabilizer replay.
Dyadic Gaussian fixtures are exact at these magnitudes. No interacting diagonalization.
"""
import numpy as np
from math import comb
from itertools import product
from functools import reduce
from fractions import Fraction as F
N=8; I=np.eye(N,dtype=complex); ann=[]
for j in range(3):
    a=np.zeros((N,N),complex)
    for m in range(N):
        if m>>j&1:
            a[m^(1<<j),m]=(-1)**((m&((1<<j)-1)).bit_count())
    ann.append(a)
t=[[a+a.T,1j*(a.T-a)] for a in ann]
c=[(t[0][s]+1j*t[1][s])/2 for s in range(2)]
W=np.diag([(-1)**((m&6).bit_count()) for m in range(N)])
assert np.array_equal(W@W,I)
for i,j in product(range(2),repeat=2):
    b=c[i].conj().T@c[j]
    assert np.array_equal(W@b@W,(i==j)*I-c[j].conj().T@c[i])
    assert np.array_equal(c[i]@c[j].conj().T+c[j].conj().T@c[i],(i==j)*I)
    assert np.array_equal(W@c[i]@W,c[i].conj().T)
    assert np.array_equal(W@t[2][i]@W,-t[2][i])
    assert np.array_equal((t[1][i]-1j*t[0][i])/2,-1j*c[i])
assert not np.array_equal(W@c[0]@W,c[0])
assert not np.array_equal(W@(c[0].conj().T@c[0])@W,-c[0].conj().T@c[0])
for d,bs,ba in [(1,1,0),(2,1,-1),(4,14,2),(8,92,-28)]:
    es=d*(d-1)//2; ea=d*(d+1)//2; order=2*d
    ws=lambda k:[j for j in range(d+1) if comb(k%order,j)%2]
    assert ((bs-es)%order==0)==(d!=1)
    assert ((ba-ea)%order==0)==(d!=1)
    print('KO',d,bs%order,es%order,ba%order,ea%order,ws(bs),ws(ba))
for i in range(2):
    assert np.array_equal(1j*t[0][i]@t[1][i],2*c[i].conj().T@c[i]-I)
U=np.zeros((N,N),complex)
for m in range(N):
    idx=[j for j in range(3) if m>>j&1]
    out=[(1,0,2)[j] for j in idx]
    sign=(-1)**((1 in idx)+sum(out[i]>out[j] for i in range(len(out)) for j in range(i+1,len(out))))
    U[sum(1<<j for j in out),m]=sign
for a in c:
    assert np.array_equal(U@a@U.T,-1j*a)
for k in range(5):
    terms=[]
    for bp,bm,p,h in product(range(k+1),repeat=4):
        if bp+bm+p+h==k and bp-bm+p-h==0:
            mult=comb(7+bp,bp)*comb(7+bm,bm)*comb(8,p)*comb(8,h)
            terms.append(((bp,bm,p,h),mult))
    total=256*sum(v for _,v in terms)
    assert total==[256,0,65536,0,4194304][k]
    print('neutral',k,total,terms if k<=2 else '')
J=np.array([[0,1],[-1,0]]); X=np.array([[0,1],[1,0]])
Z=np.diag([1,-1]); Id=np.eye(2,dtype=int)
G=[reduce(np.kron,[dict(J=J,X=X,Z=Z,I=Id)[x] for x in w])
   for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']]
words=[]
for mask in range(512):
    if mask.bit_count()<=4:
        a=reduce(np.matmul,[G[j] for j in range(9) if mask>>j&1],np.eye(16,dtype=int))
        words.append((mask,a))
for n in range(9):
    biv=[G[i]@G[j] for i in range(9) for j in range(i+1,9) if n not in (i,j)]
    fixed=[m for m,a in words if all(np.array_equal(b@a,a@b) for b in biv)]
    assert fixed==[0,1<<n],(n,fixed)
e=F(1,128)
bound=(7*e**2+76*e)/((1-e)*2*F(7,5))
assert bound<F(1,4)
print('projection squared bound rational upper',bound)
print('Weyl, charge, quarter turn, nine stabilizer commutants and bound PASS')
