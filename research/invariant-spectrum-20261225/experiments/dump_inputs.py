"""Write gamma matrices and the seed as binary for valley_projection.c. Checks the Clifford relations."""
import re, numpy as np
K='/home/claude/repos/math/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/'
t=open(K+'SU2RealGammaProbe.lean').read()
def table(name):
    b=t[t.index('private def '+name):]; b=b[:b.index('/--',10)] if '/--' in b[10:] else b
    return [[int(v) for v in re.findall(r'-?\d+',m)] for m in re.findall(r'!\[([^\]]*)\]',b)][:9]
p,s=table('perm'),table('sign')
g=np.zeros((9,16,16))
for k in range(9):
    assert len(p[k])==16==len(s[k])
    for a in range(16): g[k,a,p[k][a]]=s[k][a]
for i in range(9):
    for j in range(9): assert np.array_equal(g[i]@g[j]+g[j]@g[i],2*(i==j)*np.eye(16))
print('gamma: real symmetric', all(np.array_equal(x,x.T) for x in g),'; Clifford relations hold; gamma^8 =',np.diag(g[8]).astype(int))
g.tofile('/tmp/gamma.bin')
src=open(K+'BFSSFixed52SeedData.lean').read(); bl=re.findall(r'"([0-9a-f]*)"',src[src.index('#['):])
v=np.zeros(2**24,np.float32)
for b,x in enumerate(bl):
    for k in range(0,len(x),6): v[b*65536+int(x[k:k+4],16)]=int(x[k+4:k+6],16)-128
v.tofile('/tmp/seed.bin')
# number of SO(8)-invariant states of the light fermions (one colour) at the axis 8
n=8; D=256
def toggle(j,odd):
    m=np.zeros((D,D),complex)
    for b in range(D):
        sg=(-1)**bin(b&((1<<j)-1)).count('1'); c=b^(1<<j); occ=(b>>j)&1
        m[c,b]=sg/np.sqrt(2)*(1 if not odd else (1j if not occ else -1j))
    return m
th=[toggle(a//2,a%2) for a in range(16)]
for a in range(16):
    for b in range(16): assert np.allclose(th[a]@th[b]+th[b]@th[a],(a==b)*np.eye(D))
def J(i,j):
    m=g[i]@g[j]; return sum(m[a,b]/4*th[a]@th[b] for a in range(16) for b in range(16) if m[a,b])
def kernel(planes):
    C=sum((lambda x:x.conj().T@x)(J(i,j)) for i,j in planes); w=np.linalg.eigvalsh(C); return int((w<1e-9).sum())
P8=[(i,j) for i in range(8) for j in range(i)]
print('light fermions: invariant states of SO(8) fixing axis 8:',kernel(P8),'; of all SO(9):',kernel(P8+[(i,8) for i in range(8)]))
