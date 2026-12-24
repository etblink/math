"""Independent checks of the Gemini review of sections 3 and 4 (rotation and delocalization). numpy only; own gamma matrices and own Fock space."""
import numpy as np, itertools, math
from math import sqrt,log,exp
# --- gammas from octonion-like real representation: gamma_1..8 off-diagonal from real 8x8 cliff(0,7), gamma_9 diagonal
e=np.array([[0.,1],[-1,0]]); s1=np.array([[0.,1],[1,0]]); s3=np.diag([1.,-1]); I=np.eye(2)
k=lambda *m:__import__('functools').reduce(np.kron,m)
L=[k(e,I,s1),k(e,I,s3),k(s1,e,I),k(s3,e,I),k(I,s1,e),k(I,s3,e),k(e,e,e)]
for a,b in itertools.product(range(7),repeat=2): assert np.allclose(L[a]@L[b]+L[b]@L[a],-2*(a==b)*np.eye(8))
g=[k(e,l) for l in L]+[k(s1,np.eye(8)),k(s3,np.eye(8))]
g=[m if np.allclose(m,m.T) else None for m in g]
assert all(m is not None for m in g)
for a,b in itertools.product(range(9),repeat=2): assert np.allclose(g[a]@g[b]+g[b]@g[a],2*(a==b)*np.eye(16))
P=[(i,j) for i in range(9) for j in range(i+1,9)]; G={p:g[p[0]]@g[p[1]] for p in P}
def fock(n):  # n Majoranas pairs -> 2n Majoranas, theta^2=1/2
    Y=np.array([[0,-1j],[1j,0]]); th=[]
    for q in range(n):
        for s in (s1,Y): th.append(k(*([s3]*q+[s]+[I]*(n-q-1)))/sqrt(2))
    return th
th=fock(8); D=256; rng=np.random.default_rng(3)
lin=lambda c:np.tensordot(c,np.array(th),1)
print('A. one colour (256-dim fibre), three directions x:')
for x in (np.eye(9)[0],(np.eye(9)[0]+np.eye(9)[1])/sqrt(2),(lambda v:v/np.linalg.norm(v))(rng.normal(size=9))):
    X=sum(a*m for a,m in zip(x,g))
    Lam={p:[lin((9*X@G[p]-5*G[p]@X)[a]/224) for a in range(16)] for p in P}
    S=[lin(X[a]) for a in range(16)]              # symbol of [Q_a,chi] for grad chi = x (unit), up to -i
    # energy term: (A v)_a = sum_p Lam_p,a v_p ; A A* on F^16
    AA=np.block([[sum(Lam[p][a]@Lam[p][b] for p in P) for b in range(16)] for a in range(16)])
    n2=np.linalg.eigvalsh((AA+AA.conj().T)/2)[-1]
    # shell term: B_p = sum_a S_a Lam_p,a ; sum_p |B_p f|^2
    B=[sum(S[a]@Lam[p][a] for a in range(16)) for p in P]
    m2=np.linalg.eigvalsh(sum(b.conj().T@b for b in B))[-1]
    print(f'   |A|^2 = {n2:.10f} (5/32 = {5/32}, Cauchy-Schwarz {9/28:.6f});  shell norm^2 = {m2:.10f} (Cauchy-Schwarz 8*9/28 = {72/28:.6f})')
A,Bc=sqrt(72/7),12/sqrt(7)
print('B. delocalization at c2=8: u, audit, optimal radius, ratio, self-consistent at the audit radius (column of the report), at s*, optimised')
from math import inf
grid=np.linspace(.05,60,240000)
for u in (.1,.05,.03,.02,.01,1e-3,1e-6,1e-10,1e-20):
    F=lambda s:A/s+Bc*u*np.exp(s)
    s0=grid[np.argmin(F(grid))]
    for _ in range(60): s0-= (Bc*u*exp(s0)-A/s0**2)/(Bc*u*exp(s0)+2*A/s0**3)
    a=A/grid/sqrt(8); b=Bc*u*np.exp(grid)/sqrt(8); ok=b<1
    sc=(b[ok]+a[ok]*np.sqrt(1+a[ok]**2-b[ok]**2))/(1+a[ok]**2)
    a1=A/s0/sqrt(8); b1=Bc*u*exp(s0)/sqrt(8); sc1=(b1+a1*sqrt(1+a1*a1-b1*b1))/(1+a1*a1) if b1<1 else inf
    sd=.5*log(1/u); a2=A/sd/sqrt(8); b2=Bc*u*exp(sd)/sqrt(8); scd=(b2+a2*sqrt(1+a2*a2-b2*b2))/(1+a2*a2)
    print(f'   {u:7.0e} {F(sd)/sqrt(8):.5f} {F(s0)/sqrt(8):.5f} {F(s0)/F(sd):.5f} {scd:.5f} {sc1:.5f} {sc.min():.5f}  s*={s0:.3f}')
print('C. sector prefactor kappa(alpha,k):')
def kap(al,K,A,B,M): 
    t=sqrt(8*(1-1/al))-A*M/sqrt(al); return (t/(B*K*al))**2 if t>0 else -1
lg=lambda K:1/log(K); li=lambda K:K/(K-1)
print('   doc',kap(8,2,A,Bc,lg(2)),((7-3/log(2))/192)**2,' linear shell',kap(8,2,A,Bc,li(2)),1/36864)
for nm,a_,b_ in(('sec3',A,Bc),('review',6,6*sqrt(2))):
    for mn,M in(('log',lg),('lin',li)):
        al=np.linspace(1.05,40,1600); K=np.linspace(1.05,15,1400); AL,KK=np.meshgrid(al,K)
        MM=1/np.log(KK) if mn=='log' else KK/(KK-1); t=np.sqrt(8*(1-1/AL))-a_*MM/np.sqrt(AL); v=np.where(t>0,(t/(b_*KK*AL))**2,0); q=np.unravel_index(v.argmax(),v.shape)
        w=[(kap(8,c,a_,b_,M(c)),c) for c in K]; best=max(w); crit=min(c for z,c in w if z>0)
        print(f'   {nm:6s} {mn}: joint max {v.max():.4e} at alpha={AL[q]:.2f} k={KK[q]:.2f};  alpha=8: works for k>{crit:.2f}, max {best[0]:.4e} at k={best[1]:.2f}')
# plug delocalization bound with doc radius directly at R=8(1+C)/c: sqrt(7) <= 2A/ln(1/u)+B sqrt u ; E=(u/8)^2 (c/(1+C))^2
lo,hi=1e-9,.9
for _ in range(200):
    m=(lo+hi)/2
    lo,hi=(m,hi) if 2*A/log(1/m)+Bc*sqrt(m)<sqrt(7) else (lo,m)
print('   delocalization bound plugged in:',(lo/8)**2)
