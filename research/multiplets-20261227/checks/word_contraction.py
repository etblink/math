"""Run with Python 3 and NumPy alongside anchor_chiral_basis.py.
Argument: path to the pinned SU2RealGammaProbe.lean. No Fock-space array.
"""
from itertools import combinations, permutations
import json
from pathlib import Path
import sys
import numpy as np
from anchor_chiral_basis import matrices, require, BLOB

g = matrices(Path(sys.argv[1]).read_bytes())
eye = np.eye(16, dtype=np.int64)
orders = list(permutations(range(3)))

def sign(p):
    return (-1)**sum(p[i] > p[j] for i,j in combinations(range(3),2))

def det(a):
    return sum(sign(p)*int(a[0,p[0]])*int(a[1,p[1]])*int(a[2,p[2]]) for p in orders)

def K(x):
    return np.einsum('ia,ibs->bas', x, g).reshape(16,48)

def check(x):
    # All |x_ia| <= 3, T <= 243. K(x) entries <= 27.
    # Each intermediate in the matrix products below is bounded by 10^14.
    require(np.max(np.abs(x)) <= 3, "fixture range")
    M = x.T @ x
    T = int(np.trace(M))
    V = (T*T-int(np.trace(M@M)))//2
    dt = det(M)
    require(T > 0 and 0 <= 3*T*dt <= V*V, "Gram inequality")
    dV = 2*x@(T*np.eye(3,dtype=np.int64)-M)
    k = K(x)
    require(np.array_equal(k@k.T,T*eye), "normalized CAR")
    require(np.array_equal(K(T*dV-V*x)@k.T,3*T*V*eye), "gradient contraction")
    # Literal epsilon sum for sqrt(2) pot. Contract theta by the CAR.
    P = np.zeros((16,3,16), dtype=np.int64)
    for i,j in permutations(range(9),2):
        for a,b,c in orders:
            P[:,a,:] += sign((a,b,c))*x[i,b]*x[j,c]*(g[i]@g[j])
    raw = P.reshape(16,48)@k.T
    # Independent exterior cubic, using the 84 maximal minors.
    U = sum(det(x[[i,j,k],:])*(g[i]@g[j]@g[k]) for i,j,k in combinations(range(9),3))
    require(np.array_equal(raw,6*U), "orientation or factor")
    require(np.array_equal(U.T,-U) and np.array_equal(U@U.T,dt*eye), "volume square")
    if dt:
        for wrong in (-6, 3):
            require(not np.array_equal(raw,wrong*U), "control missed")
    return int(dt>0), int(dt>0 and 3*T*dt==V*V)

def cases():
    for rows in combinations(range(9),3):
        for order in orders:
            x = np.zeros((9,3),dtype=np.int64)
            x[list(rows),list(order)] = 1
            yield x
    for rank in (1,2):
        yield np.eye(9,3,dtype=np.int64) @ np.diag([1,int(rank==2),0])
    import random
    rng = random.Random(20261228)
    for _ in range(64):
        yield np.array([[rng.randrange(-3,4) for _ in range(3)] for _ in range(9)],dtype=np.int64)

results = [check(x) for x in cases()]
full, sharp = map(sum,zip(*results))
print(json.dumps(dict(blob=BLOB, cases=len(results), full_rank=full,
                      positive_equality=sharp, sign_controls=full,
                      factor_controls=full, status="PASS"),sort_keys=True,indent=2))
