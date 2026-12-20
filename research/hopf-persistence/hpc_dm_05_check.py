import numpy as np
from itertools import product,combinations
from functools import reduce
I=np.eye(2,dtype=np.int64); J=np.array([[0,1],[-1,0]],dtype=np.int64); X=np.array([[0,1],[1,0]],dtype=np.int64); Z=np.diag([1,-1]); letters=dict(I=I,J=J,X=X,Z=Z)
G=[reduce(np.kron,(letters[c] for c in w)) for w in 'JIIJ JIJX JXJZ JZJZ JJIZ JJXX JJZX XIII ZIII'.split()]
assert all(np.array_equal(g.T,g) for g in G)
assert all(np.array_equal(g@h+h@g,2*np.eye(16,dtype=np.int64)*(i==j)) for i,g in enumerate(G) for j,h in enumerate(G))
C=[]
for a in range(3):
 c=np.zeros((3,3),dtype=np.int64); b=(a+1)%3; d=(a+2)%3;c[b,d]=1;c[d,b]=-1;C.append(c)
comm=lambda a,b:a@b-b@a
n=0
for r,s in combinations(range(9),2):
 A=G[r]@G[s]; Q=np.kron(A,np.eye(3,dtype=np.int64)); acc=np.zeros_like(Q)
 for i,a in product(range(9),range(3)):
  L=np.kron(G[i],C[a]); e=-2*np.kron(G[s],C[a]) if i==r else 2*np.kron(G[r],C[a]) if i==s else np.zeros_like(Q)
  assert np.array_equal(comm(Q,L),e); n+=1
  acc+=2*comm(L,comm(L,Q))
 assert np.array_equal(acc,-32*Q)
print('Clifford symmetry: 9/9; CAR: 81/81')
print('Spin-Yukawa coefficient commutators:',n,'/',n)
print('Double commutator coefficient identities: 36/36, -32 Q')
W=[(1,*w) for w in product((-1,1),repeat=3)]
def four(S):return [sum(3*w[k]*(1-2*(j in S)) for j,w in enumerate(W)) for k in range(4)]
S,T=four({0,1}),four({2,6}); assert S==[12,12,12,0] and T==[12,0,-12,12]
assert [s+3*t for s,t in zip(S,T)]==[48,12,-24,36]
print('DM-04 expectation (times 8):', [s+3*t for s,t in zip(S,T)])
print('PASS')
