"""HPC-0ABC: small dyadic source-label Weyl fixture and exact KO residue controls.
Not a full 24-mode replay or a proof of the global bundle decompositions.
"""
import numpy as np
from math import comb
# Original packed first spin pair: modes (0,1,2), phases 0,1.
N=8
I=np.eye(N,dtype=complex)
ann=[]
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
checks=0
for i in range(2):
    assert np.array_equal(W@c[i]@W,c[i].conj().T)
    assert np.array_equal(W@t[2][i]@W,-t[2][i])
    assert np.array_equal((t[1][i]-1j*t[0][i])/2,-1j*c[i])
    for j in range(2):
        b=c[i].conj().T@c[j]
        rhs=(i==j)*I-c[j].conj().T@c[i]
        assert np.array_equal(W@b@W,rhs)
        assert np.array_equal(c[i]@c[j].conj().T+c[j].conj().T@c[i],(i==j)*I)
        checks+=1
assert not np.array_equal(W@c[0]@W,c[0])
assert not np.array_equal(W@(c[0].conj().T@c[0])@W,-c[0].conj().T@c[0])
for d,bs,ba in [(1,1,0),(2,1,-1),(4,14,2),(8,92,-28)]:
    es=d*(d-1)//2
    ea=d*(d+1)//2
    order=2*d
    ws=lambda k: [j for j in range(d+1) if comb(k%order,j)%2]
    assert ((bs-es)%order==0)==(d!=1)
    assert ((ba-ea)%order==0)==(d!=1)
    assert d%order!=0
    print(d,'sym',bs%order,es%order,ws(bs),ws(es),'skew',ba%order,ea%order,ws(ba),ws(ea),'ambient',d%order)
print('CAR and bilinear pairs',checks,'Weyl and negative controls PASS')
