"""Independent floating-point check of the constants used in Claim A (C-level evidence, not a proof)."""
import numpy as np, contextlib, io, runpy, os
with contextlib.redirect_stdout(io.StringIO()):
    g=runpy.run_path(os.path.join(os.path.dirname(os.path.abspath(__file__)),'zero_mode_identity.py'))['g']
eps=np.zeros((3,3,3)); 
for a,b,c,s in[(0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(2,1,0,-1),(1,0,2,-1)]: eps[a,b,c]=s
G=np.array(g,float); rng=np.random.default_rng(7)
def ground(x):  # lowest eigenvalue of the 48-Majorana bilinear, normalised so x=u n^T has 16 modes of frequency sqrt2|u|
    A=np.sqrt(2)*np.einsum('abc,ic,ist->asbt',eps,x,G).reshape(48,48); assert np.allclose(A,-A.T)
    return -0.5*np.sort(np.linalg.eigvalsh(1j*A))[24:].sum()
r=[]; 
for rank in(1,2,3):
    d=[]
    for _ in range(200):
        x=rng.normal(size=(9,rank))@rng.normal(size=(rank,3)); s=np.linalg.svd(x,compute_uv=False)
        t=max(np.roots([1,0,-(s@s),-2*s.prod()]).real); d.append((abs(ground(x)/(8*np.sqrt(2))+t),t/np.linalg.norm(x)))
    d=np.array(d); print(f'rank {rank}: max|E0/(8 sqrt2)+t| = {d[:,0].max():.1e}, max t/|x| = {d[:,1].max():.6f}')
print('bound 2/sqrt3 =',2/np.sqrt(3))
for N in(3,4,5,8): print('N',N,'largest cell half-angle (deg)',np.degrees(np.arctan((N-2)/8)))
e,h=.02,.1; d=1-np.sqrt(1-e); print('eta=.1, eps=.02, N=3: c =',np.sqrt(2)*(((1-d)-8*d)*np.sqrt(1-h*h)-8*h))
