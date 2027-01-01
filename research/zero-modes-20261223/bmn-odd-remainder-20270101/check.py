"""Exact finite checks. Python 3 + NumPy. Run with the pinned repository root."""
import sys, re, hashlib, json
from pathlib import Path
from itertools import combinations
from math import prod
import numpy as np
if not __debug__: raise RuntimeError("assertions required")
root=Path(sys.argv[1])
K=root/'lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler'
paths=[K/'SU2RealGammaProbe.lean',root/'research/zero-modes-20261223/bmn-r1-20261231/lean/BMNR1Spin.lean',
       K/'OperatorDependencies/SU2BFSSG1APairedThetaProbe.lean',K/'OperatorDependencies/SU2BFSSG4GMajoranaModeCovarianceProbe.lean']
hashes=['f7db1bc6e1123df10d3f994f250515ba9991b206510de77ec417bd05ce05cf6a','c31f2273c09379d115ba8bb9947fd9d8e14efeb51a910d07b7c49615140b3cea','ba8e0643450029a266726aabc6a1f9ded213c35974ecd4bb1d4afd322ca99bb6','2658f9344cf45a36e1c96b6772e9df605598b94ac823e0ff8532566ed9f59d25']
def read(p,h):
    s=p.read_text().rstrip()+'\n'
    assert hashlib.sha256(s.encode()).hexdigest()==h, p
    return s
g,b,labels,phase=[read(p,h) for p,h in zip(paths,hashes)]
def tab(n):
    rows=re.findall(r'!\[([^\]]*)\]',g.split('private def '+n+' ')[1])[:9]
    return np.array([[int(x) for x in re.findall(r'-?\d+',r)] for r in rows],dtype=np.int64)
I=np.eye(16,dtype=np.int64)
G=I[tab('perm')]*tab('sign')[:,:,None]
for i,A in enumerate(G):
    assert np.array_equal(A,A.T)
    for j,B in enumerate(G): assert np.array_equal(A@B+B@A,2*(i==j)*I)
T=G[0]@G[1]@G[2]
u=np.array([int(x) for x in re.search(r'def u : Vec := !\[([^\]]+)\]',b)[1].split(',')],dtype=np.int64)
planes=[(0,1),(3,4),(5,6),(7,8)]
assert all(np.array_equal(G[i]@G[j]@u,G[7]@G[8]@u) for i,j in planes)
def turn(A):
    # Product in color-major, then spin order. Reference pairs (2j,2j+1).
    pairs=[(p,q,int(A[p,q])) for p,q in combinations(range(16),2) if A[p,q]]
    w=[x for p,q,s in pairs for x in (p,q)]
    assert sorted(w)==list(range(16))
    inv=sum(x>y for i,x in enumerate(w) for y in w[i+1:])
    return ((-1)**inv*prod(s for p,q,s in pairs))**3
signs=[turn(G[i]@G[j]) for i,j in combinations(range(9),2)]
assert signs==[1]*36
flip=I.copy(); flip[0,0]=-1
assert turn(flip@G[7]@G[8]@flip)==-1
# In units of -i/2, collect the coefficient of x_l in [paperJ,D_mass].
B=[(2 if l<3 else -1)*G[l]@T for l in range(9)]
bad=0
for i,j in planes:
    A=G[i]@G[j]
    for l in range(9):
        orbital=2*((l==j)*B[i].T-(l==i)*B[j].T)
        spin=B[l].T@A
        assert np.array_equal(orbital+spin,A@B[l].T)
        bad+=int(not np.array_equal(-orbital+spin,A@B[l].T))
assert bad==8
results=[]
for v,row in zip([u,G[0]@G[2]@u,G[0]@G[3]@u],[[2,-1,-1,-1],[-2,-1,-1,-1],[2,-1,1,1]]):
    assert v@v==4
    X=G@v
    L=(G@(T@v))*np.array([2]*3+[-1]*6)[:,None]
    R=X@L.T
    target=np.zeros((9,9),dtype=np.int64)
    for (i,j),a in zip(planes,row): target[i,j]=4*a;target[j,i]=-4*a
    assert np.array_equal(R,target)
    assert np.array_equal(L@L.T,4*np.diag([4]*3+[1]*6))
    cubic={}
    for i,j,k in combinations(range(9),3):
        c=sum(int((-G[a]@X[d])@L[e]) for a,d,e in [(i,j,k),(j,k,i),(k,i,j)])
        if c: cubic[str((i,j,k))]=c
    assert cubic=={'(0, 1, 2)':-24}
    assert 2*cubic['(0, 1, 2)']//(4*2)==-6
    results.append(dict(angular_sum=sum(row),cubic=-6))
# Opposite weights saturate the signed component comparison but cancel in mean.
assert sum([1,-1])==0 and sum(map(abs,[1,-1]))==2
print(json.dumps(dict(planes_with_positive_turn_sign=len(signs),orientation_flip=-1,
      increasing_triples_all_spinors=3*84,mass_covariance_blocks=36,reversed_orbital_failures=bad,spinors=results),indent=2))
