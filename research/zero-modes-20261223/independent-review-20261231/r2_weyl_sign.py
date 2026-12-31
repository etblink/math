"""R2. Weyl phase on explicit Fock vectors. Every operator involved is even and preserves blocks of four spin labels
{a, g7g8 a, T a, T g7g8 a} x 3 colours = 12 Majoranas (dimension 64), so the full phase is the product over the four blocks.
Compares  W psi_b  (colour half-turn about fast colour 0) with  R psi_b (spatial half-turn in the 7-8 plane), where
psi_b = (fast ground line at b=+e8) x (slow T vacuum)."""
import numpy as np
from literal import *
X=np.array([[0,1],[1,0]],complex); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1,-1]).astype(complex)
def maj(n):
    out=[]
    for k in range(n):
        for s_ in (X,Y):
            m=np.eye(1)
            for j in range(n): m=np.kron(m,Z if j<k else (s_ if j==k else np.eye(2)))
            out.append(m)
    return out
Gm=maj(6); I=np.eye(64); g78=G[7]@G[8]; tot=1; seen=set()
def expq(M,lab,t):                       # exp( t/4 Gamma^t M Gamma ), M real skew -> acts Gamma-linearly
    from scipy.linalg import expm
    A=sum(M[a,b]*Gm[i]@Gm[j] for i,a in enumerate(lab) for j,b in enumerate(lab) if M[a,b]); return expm(t/4*A)
J2=ad(np.eye(3)[2]); J0=ad(np.eye(3)[0])
fast=np.kron(G[8],J2)                    # Yukawa matrix at b=e8 along colour 2: -h K_j g_j -> sign fixed below
slowP=np.diag([0,0,1]); Tslow=np.kron(T,slowP)
for a in range(16):
    if a in seen: continue
    blk=[]
    for z in (I16[a],g78@I16[a],T@I16[a],T@g78@I16[a]): blk.append(int(np.nonzero(z)[0][0]))
    assert len(set(blk))==4; seen|=set(blk)
    lab=[3*p+c for p in blk for c in range(3)]
    H=sum((1j/2)*0.5*(-fast+1.5*Tslow)[p,q]*Gm[i]@Gm[j] for i,p in enumerate(lab) for j,q in enumerate(lab) if (-fast+1.5*Tslow)[p,q])
    w,V=np.linalg.eigh(H); assert w[1]-w[0]>.5; psi=V[:,0]
    S=np.kron(spin(E(7,8))/4,np.eye(3)); C=np.kron(np.eye(16),J0)
    # U_c(g) theta(z) U_c^-1 = theta(g z): generator sum (1/4) M_ab G_a G_b with [.,G_c] = sum_a M_ac G_a ; same for spin
    R=expq(S,lab,np.pi); W=expq(C,lab,np.pi)
    zz=np.random.default_rng(0).normal(size=12); th=sum(z*g for z,g in zip(zz,Gm)); full=np.zeros(48); full[lab]=zz
    from scipy.linalg import expm
    for O,M in ((R,S),(W,C)):
        y=(expm(np.pi*M)@full)[lab]; assert np.allclose(O@th@O.conj().T,sum(z*g for z,g in zip(y,Gm)))
    ph=(R@psi).conj()@(W@psi); assert abs(abs(ph)-1)<1e-9; tot*=ph; print("block",sorted(blk),"phase",np.round(ph,9))
print("total Weyl phase <R psi, W psi> =",np.round(tot,9)); assert abs(tot-1)<1e-8
# contraction cancelling the density term, at a generic centre b
rng=np.random.default_rng(3); b=rng.normal(size=9); nb=b/np.linalg.norm(b)
Mf=np.kron(sum(nb[i]*G[i] for i in range(9)),J2[:2,:2]); w,V=np.linalg.eigh(1j*(-Mf)); 
# ground covariance <theta_a theta_b>=1/2(1 + i K), K=sign structure; same-colour part must be 1/2 delta
occ=V[:,w<0]@V[:,w<0].conj().T     # projector on annihilating combinations (up to conjugation)
for A in (0,1): assert np.allclose(occ[A::2,A::2],np.eye(16)/2)
print("same-colour fast contraction = 1/2 delta at generic b: density term cancels exactly")
