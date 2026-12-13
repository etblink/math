import itertools
import numpy as np
from scipy.sparse import csr_matrix
I=np.eye(2,dtype=np.int64); J=np.array([[0,1],[-1,0]],dtype=np.int64); X=np.array([[0,1],[1,0]],dtype=np.int64); Z=np.diag([1,-1]); D=dict(I=I,J=J,X=X,Z=Z)
from functools import reduce
G=np.array([reduce(np.kron,[D[c] for c in w]) for w in ['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']]); E=np.eye(16,dtype=np.int64)
assert all(np.array_equal(g,g.T) for g in G)
assert all(np.array_equal(g@h+h@g,2*E if i==j else 0*E) for i,g in enumerate(G) for j,h in enumerate(G))
# Independent exact occupation-space test; integer negative-eigenspace wedges.
def wedge(v, vec):
    out={}
    for mask,c in v.items():
        for i,a in vec.items():
            if not mask>>i&1:
                m=mask|1<<i
                out[m]=out.get(m,0)+c*a*(-1)**((mask&((1<<i)-1)).bit_count())
    return {k:v for k,v in out.items() if v}
def exc(mask,a,b):
    if not mask>>b&1: return None
    s=(-1)**((mask&((1<<b)-1)).bit_count()); mask^=1<<b
    if mask>>a&1: return None
    s*=(-1)**((mask&((1<<a)-1)).bit_count());return mask|1<<a,s
def apply(v,a,b):
    o={}
    for m,c in v.items():
        for i,j in [(a,b),(b,a)]:
            r=exc(m,i,j)
            if r:
                n,s=r;o[n]=o.get(n,0)+s*c
        if a==b: o[m]=o.get(m,0)-c
    return {k:v for k,v in o.items() if v}
D2=np.einsum('ac,bd->abcd',E,E)+np.einsum('ad,bc->abcd',E,E)
S=np.einsum('ab,cd->abcd',E,E)+D2
C=np.einsum('iab,icd->abcd',G,G)
q2sum=np.zeros_like(C)
for idx,g in enumerate(G):
    v={0:1};count=0
    for i in range(16):
        j=int(np.flatnonzero(g[i])[0]); s=int(g[i,j])
        if j==i and s==-1: vec={i:1}
        elif i<j: vec={i:1,j:-s}
        else: continue
        v=wedge(v,vec);count+=1
    assert count==8
    n=sum(c*c for c in v.values())
    rows=[];cols=[];vals=[]
    for a,b in itertools.product(range(16),repeat=2):
        for m,c in apply(v,a,b).items(): rows.append(16*a+b);cols.append(m);vals.append(c)
    mat=csr_matrix((np.array(vals,dtype=np.int64),(rows,cols)),shape=(256,65536))
    gram=(mat@mat.T).toarray().reshape(16,16,16,16)
    pred=2*np.einsum('ab,cd->abcd',g,g)+D2-np.einsum('ac,bd->abcd',g,g)-np.einsum('ad,bc->abcd',g,g)
    assert np.array_equal(2*gram,n*pred),idx
    q2sum+=pred
    print('gamma',idx,'norm2',n,'65536 exact moments passed')
assert np.array_equal(3*C,q2sum-9*D2+S)
a,b=0,1
for idx in [7,8]:
    g=G[idx];q=g[a,a]*g[b,b]-g[a,b]**2
    print('axis',idx,'Q_0011',q)
assert G[7,0,0]*G[7,1,1]-G[7,0,1]**2==0
assert G[8,0,0]*G[8,1,1]-G[8,0,1]**2==1
print('ATG07_EXACT_MOMENTS_PASS',9*16**4,'isotropic tensor entries',C.size)
