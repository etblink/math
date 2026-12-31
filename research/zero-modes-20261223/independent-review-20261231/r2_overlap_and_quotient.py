"""R2. (i) pointwise test of the claimed chart compatibility of the leading lift, density and Gaussian factors included;
(ii) the projected Rayleigh quotient at explicit cutoffs; (iii) the G-invariant axis-2 chart as a would-be simplification."""
import numpy as np
from literal import *
from scipy.linalg import expm
r2=np.sqrt(2); rng=np.random.default_rng(5)
def rotG():                                             # random element of the sum-zero torus on R^9
    t=rng.uniform(0,2*np.pi,3); t=[*t,-t.sum()]
    return expm(sum(a*E(*p) for a,p in zip(t,[(0,1),(3,4),(5,6),(7,8)])))
def J3(): return ad(np.eye(3)[2])
def lift(x,h):
    """x 9x3 -> slow b (b_8>0), scalar amplitude of chi_b/sqrt(density) (f removed), fermion covariance K (48x48), colour frame used"""
    L=np.linalg.norm(x[8]); q=x[8]/L; b=x@q; tv=(x-np.outer(b,q))*np.sqrt(h); nb=np.linalg.norm(b); om=r2*nb
    y=tv-np.outer(b,b@tv)/nb**2
    amp=(b[8]/nb)*(om/np.pi)**4*np.exp(-om*(y**2).sum()/2)/b[8]           # density^(1/2) ~ b_8 (common h^-4 dropped)
    H=-np.kron(np.einsum('i,iab->ab',b/nb,G),ad(q))+1.5*np.kron(T,np.outer(q,q))    # fast Yukawa + slow mass vacuum
    w,V=np.linalg.eigh(1j*H); K=(1j*(V*np.sign(w))@V.conj().T).real
    return b,amp,K
print("h, max |amp ratio-1|, min |<fermion overlap>|, max |b'-g^-1 b| (over 200 random (g,b,t); both signs of (g^-1 b)_8 occur)")
data=[]
while len(data)<200:
    g=rotG(); b=rng.normal(size=9); b[8]=abs(b[8]); q=rng.normal(size=3); q/=np.linalg.norm(q); bp=g.T@b
    if b[8]<.3 or abs(bp[8])<.3: continue
    tv=rng.normal(size=(9,3))*.5; tv-=np.outer(tv@q,q); tv[8]=0; data.append((g,b,q,tv))
print("   sign flips among samples:",sum((g.T@b)[8]<0 for g,b,q,tv in data))
for h in (1e2,1e4,1e6,1e8):
    d=[0,1,0]
    for g,b,q,tv in data:
        x=np.outer(b,q)+tv/np.sqrt(h); b1,a1,K1=lift(x,h); b2,a2,K2=lift(g.T@x,h)
        Sg=None
        # transport K2 by the spin lift of g: S K S^t with S gamma_i S^t = g_ji gamma_j ; solve from the generator
        from scipy.linalg import logm
        F=logm(g).real; Sg=np.kron(expm(np.einsum('ij,iab,jbc->ac',F,G,G)/4),np.eye(3)); K2g=Sg@K2@Sg.T
        ov=abs(np.linalg.det((K1+K2g)/2))**.25
        d=[max(d[0],abs(a2/a1-1)),min(d[1],ov),max(d[2],np.abs(b2-np.sign((g.T@b)[8])*(g.T@b)).max())]
    print(f"{h:.0e}  {d[0]:.2e}  {d[1]:.6f}  {d[2]:.2e}")
assert d[0]<2e-3 and d[1]>.999
# (ii) quotient. g=F/Omega ; density Omega^2 = prod sqrt(|s|/pi) exp(-|s| b^2)
def step(z):
    z=np.clip(z,0,1); a=np.where(z>0,np.exp(-1/np.maximum(z,1e-300)),0); b=np.where(z<1,np.exp(-1/np.maximum(1-z,1e-300)),0); return a/(a+b)
def quotient(e,M,nr=1200,nphi=720,nk=60):
    # polar (r,phi) in the 7-8 plane, rho=|b_3..6| (4 dims, |s|=1), sigma=|b_0..2| (3 dims, |s|=2)
    gl=lambda n,a,b:(lambda x,w:((b-a)/2*x+(a+b)/2,(b-a)/2*w))(*np.polynomial.legendre.leggauss(n))
    r,wr=gl(nr,0,8); ph=(np.arange(nphi)+.5)*np.pi/2/nphi; rho,wq=gl(nk,0,7); sig,ws=gl(nk,0,5)
    wr=wr*2*r*np.exp(-r*r); wq=wq*2*rho**3*np.exp(-rho**2)*1.0; ws=ws*4*np.pi*sig**2*(2/np.pi)**1.5*np.exp(-2*sig**2)
    assert abs(wr.sum()-1)<1e-9 and abs(wq.sum()-1)<1e-9 and abs(ws.sum()-1)<1e-9
    c=np.sin(ph)[None]*r[:,None]; eta=step(c/e-1); de=1e-6; deta=(step(c/e-1+de)-step(c/e-1-de))/(2*de*e)
    k2=(rho[:,None]**2+sig[None]**2).ravel(); wk=np.outer(wq,ws).ravel()
    N=D=P=0
    for a,w in zip(k2,wk):
        if w<1e-14: continue
        R=np.sqrt(r*r+a); z=1-step(R/M-1); dz=-(step(R/M-1+de)-step(R/M-1-de))/(2*de*M)
        f=c*eta; N+=w*(wr*z*z*(f*f).mean(1)).sum()/2                               # hemisphere = half the double cover
        d8=eta+c*deta; # |grad(f z)|^2 = z^2 d8^2 + 2 z f d8 dz b8/R + f^2 dz^2
        D+=w*(wr*((z[:,None]*d8)**2+2*(z*dz/R)[:,None]*f*d8*c+(f*dz[:,None])**2).mean(1)).sum()/2/2
        P+=w*(wr*z*z*f.mean(1)**2).sum()/2
    return N,D,P,D/P
print("limit values: 1/4, 1/4, 2/pi^2 =",round(2/np.pi**2,6),", quotient pi^2/8 =",round(np.pi**2/8,6))
for e,M in ((.4,4),(.2,4),(.1,4),(.05,4),(.02,4),(.005,5)):
    N,D,P,Q=quotient(e,M,nr=3000 if e<.03 else 1200,nphi=2400 if e<.03 else 720,nk=24); print(f"eps={e} M={M}: |f|^2={N:.5f} |Df|^2={D:.5f} |P_G f|^2={P:.5f} quotient={Q:.4f}")
print("(iii) axis-2 chart (G-invariant, no overlaps): |f|^2=1/8,|D f|^2=1/4, quotient 2 exactly = Dirichlet oscillator bottom: NOT < 2")
