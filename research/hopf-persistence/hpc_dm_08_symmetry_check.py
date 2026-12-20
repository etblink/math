"""Exact coefficient checks for the Gamma9 covariant-vector rigidity lemma.
Gamma9 words from etblink/math blob b9b8192055c70f0d001d7982669b9823c55562ed.
No Fock vector or Hamiltonian computation.
"""
import itertools as it
import numpy as np
from functools import reduce
I=np.eye(2,dtype=np.int64); J=np.array([[0,1],[-1,0]],dtype=np.int64)
X=np.array([[0,1],[1,0]],dtype=np.int64); Z=np.diag([1,-1]).astype(np.int64)
letters=dict(I=I,J=J,X=X,Z=Z)
G=[reduce(np.kron,(letters[c] for c in w)) for w in 'JIIJ JIJX JXJZ JZJZ JJIZ JJXX JJZX XIII ZIII'.split()]
Id=np.eye(16,dtype=np.int64)
assert all(np.array_equal(g.T,g) for g in G)
assert all(np.array_equal(g@h+h@g,2*Id*(i==j)) for i,g in enumerate(G) for j,h in enumerate(G))
S=[a for k in range(5) for a in it.combinations(range(9),k)]
W=[reduce(np.matmul,(G[i] for i in a),Id) for a in S]
assert len(W)==256
flat=np.stack([w.ravel() for w in W]); assert np.array_equal(flat@flat.T,16*np.eye(256,dtype=np.int64))
print('Clifford word orthogonality: 65536/65536')
# Pi rotation in a plane p,q: spin conjugation by Gp Gq.
# For fixed vector component i, the sign character must equal (-1)^(i in {p,q}).
planes=list(it.combinations(range(9),2)); candidates=[set(range(256)) for _ in range(9)]
checks=0
for p,q in planes:
    U=G[p]@G[q]
    for j,(a,w) in enumerate(zip(S,W)):
        sign=(-1)**((p in a)+(q in a))
        assert np.array_equal(U@w@U.T,sign*w); checks+=1
        for i in range(9):
            if sign!=(-1)**(i in (p,q)): candidates[i].discard(j)
assert [tuple(S[next(iter(c))]) for c in candidates]==[(i,) for i in range(9)]
assert all(len(c)==1 for c in candidates)
print(f'Pi rotation word conjugations: {checks}/{checks}')
print('Vector-character survivors:', [S[next(iter(c))] for c in candidates])
# U=(I+GpGq)/sqrt(2): use integer numerator.
for p,q in planes:
    U=Id+G[p]@G[q]
    assert np.array_equal(U@U.T,2*Id)
    assert np.array_equal(U@G[p]@U.T,-2*G[q])
    assert np.array_equal(U@G[q]@U.T,2*G[p])
print('Quarter-turn coefficient transports: 72/72')
print('PASS')
