"""R1 counterexample search + R3 normal modes. All from literal.py; floating linear algebra, spectra are rounded to
the nearest quarter after an explicit 1e-9 check. m=1, and for the wells h=1 in y=hx coordinates (exact normal models)."""
import itertools, collections, numpy as np
from literal import *
from scipy.optimize import minimize
I3=np.eye(3); planes=[(0,1),(3,4),(5,6),(7,8)]; r2=np.sqrt(2)
# averaged potential and fermion matrix assembled from the sixteen literal charges (not from the closed formula)
K=[charge(v) for v in I16]
def U(x): return sum(((r2*np.einsum('sab,a,b->s',q,x,x)+l@x)**2).sum() for k,q,l in K)/32
def hessU(x):
    H=np.zeros((27,27))
    for k,q,l in K:
        d=2*r2*np.einsum('sab,a->sb',q,x)+l; V=r2*np.einsum('sab,a,b->s',q,x,x)+l@x
        H+=d.T@d+2*r2*np.einsum('s,sab->ab',V,q)
    return H/16
def B(x):                                # q contains (i/2) theta^t B theta ; from -(i/2) theta^t N theta
    N=np.zeros((48,48))
    for k,q,l in K:
        M=k@(2*r2*np.einsum('sab,a->sb',q,x)+l).T; N+=M-M.T
    return -N/16
def adr(w): return r2*ad(w)
def wells():
    x0=np.zeros(27); x1=np.zeros(27)
    for a in range(3): x1[3*a+a]=r2
    return x0,x1
def modes(x,color):
    """letters (E, weights in the four planes, colour weight) of creation operators for the normal model at x"""
    H,Bm=hessU(x),B(x); assert abs(U(x))<1e-12
    # symmetry operators on boson (27) and Majorana (48) spaces: J_p, combined with colour at the nonzero well
    opsb,opsf=[],[]
    for i,j in planes:
        F=np.kron(E(i,j),I3).astype(float); S=np.kron(spin(E(i,j))/4,I3)
        if x.any() and i==0:
            # colour w=c e_2 with F x + (1 (x) ad w) x = 0
            A=np.kron(np.eye(9),adr(I3[2])); c=-(A@x)@(F@x)/((A@x)@(A@x)); assert np.allclose(F@x+c*A@x,0)
            F=F+c*A; S=S+c*np.kron(np.eye(16),adr(I3[2]))
        opsb.append(1j*F); opsf.append(1j*S)
    if color: opsb.append(1j*np.kron(np.eye(9),adr(I3[2])/r2)); opsf.append(1j*np.kron(np.eye(16),adr(I3[2])/r2))
    rng=np.random.default_rng(1); c=rng.normal(size=len(opsb))
    for O in opsb: assert np.allclose(O@H,H@O)
    for O in opsf: assert np.allclose(O@Bm,Bm@O)
    out=[]
    for A,ops,isf in ((H.astype(complex),opsb,0),(1j*Bm,opsf,1)):
        w,V=np.linalg.eigh(A+1e-3*sum(ci*O for ci,O in zip(c,ops)))
        for k in range(len(w)):
            v=V[:,k]; e=(v.conj()@A@v).real; lam=[(v.conj()@O@v).real for O in ops]
            assert all(np.allclose(O@v,l*v,atol=1e-8) for O,l in zip(ops,lam)) and np.allclose(A@v,e*v,atol=1e-8)
            if not isf:
                if e<1e-9: continue
                e=np.sqrt(e)
            elif e<0: continue           # annihilators
            row=(isf,)+tuple(np.round([e]+lam,9)); assert np.allclose(np.array(row)*4,np.round(np.array(row)*4)); out.append(row)
    return out,H,Bm
def enum(let,Emax,ncol):
    """multiplicities Z[(E,weights..,parity)] by dynamic programming"""
    Z=collections.Counter({(0,)*(len(let[0])-1)+(0,):1})
    for f,*w in let:
        w=[int(round(4*x)) for x in w]; N=collections.Counter()
        for key,mu in Z.items():
            n=0
            while key[0]+n*w[0]<=4*Emax and (not f or n<2):
                N[tuple(a+n*b for a,b in zip(key[:-1],w))+((key[-1]+f*n)%2,)]+=mu; n+=1
        Z=N
    return Z
def scan(name,Z,color,weyl=None):
    """G-fixed: four plane weights equal; colour singlets = mult(c=0)-mult(c=1)."""
    st=collections.Counter()
    for key,mu in Z.items():
        e,w,par=key[0]/4,[x/4 for x in key[1:5]],key[-1]
        if color:
            c=key[5]/4
            if c==0: st[(e,*w,par)]+=mu
            elif c==1: st[(e,*w,par)]-=mu
        else: st[(e,*w,par)]+=mu
    st={k:v for k,v in st.items() if v}; assert min(st.values())>0
    fixed=[(e,w[0],p,n) for (e,*w,p),n in st.items() if len(set(w))==1]
    assert all((p==1)==(abs(2*j)%2==1) for e,j,p,n in fixed)                       # odd <-> half-integral
    assert min(e-5*j for e,j,p,n in fixed)>=0 and min(e+3*j for e,j,p,n in fixed)>=0  # auxiliary squares
    odd=sorted((e-j,e,j,n) for e,j,p,n in fixed if p); ev=sorted((e-j,e,j,n) for e,j,p,n in fixed if not p)
    print(f"{name}: min D_u^2 on odd G-fixed = {odd[0][0]} at (E,j,mult) {[o[1:] for o in odd if o[0]==odd[0][0]][:4]}; min of D_u^2-4|j| over fixed = {min(e-j-4*abs(j) for e,j,p,n in fixed)}; min |q-weighted| D_u^2-(4/5)E = {min(e-j-.8*e for e,j,p,n in fixed):.3f}; next even {[o for o in ev if o[0]>0][0]}; #zero {sum(o[3] for o in ev if o[0]==0)}")
    R=(2,-1,-1,-1); un=sorted((e+sum(a*b for a,b in zip(R,w)),e,w) for (e,*w,p),n in st.items() if p)
    print("    control, G-invariance dropped: min D_u^2 on odd =",un[0])
x0,x1=wells()
for nm,x in (("M0",x0),("M1",x1)):
    let,H,Bm=modes(x,color=(nm=="M0"))
    cb=collections.Counter(l[1] for l in let if not l[0]); cf=collections.Counter(l[1] for l in let if l[0])
    print(nm,"boson freq",dict(cb),"zero modes",int((np.linalg.eigvalsh(H)<1e-9).sum()),"fermion freq",dict(cf),"floor",sum(k*v for k,v in cb.items())/2-sum(k*v for k,v in cf.items())/2)
    # letterwise positivity of all three charge squares: extends the finite scan (E<=8) to every occupation number
    for R in ((2,-1,-1,-1),(-2,-1,-1,-1),(2,-1,1,1)): assert min(l[1]+sum(a*b for a,b in zip(R,l[2:6])) for l in let)>=0
    scan(nm,enum(let,8,1),nm=="M0")
# separated valley: abelian slow system (one Cartan colour) with the Weyl reflection (b,theta)->-(b,theta)
let0,_,_=modes(x0,True); slow=[l[:-1] for l in let0 if abs(l[-1])<1e-9]; assert len(slow)==9+8
Z=enum([l[:1]+l[1:]+(1,) for l in slow],8,0)      # last weight counts quanta
Zw=collections.Counter({k[:5]+(k[-1],):0 for k in Z})
for k,mu in Z.items():
    if (k[5]//4)%2==0: Zw[k[:5]+(k[-1],)]+=mu
scan("separated slow, Weyl-even",+Zw,False)
# zero set of U and the coercive bound, by adversarial search
rng=np.random.default_rng(0); bad=0; res=collections.Counter()
for t in range(60):
    o=minimize(U,rng.normal(size=27)*rng.uniform(.3,2.5),method='BFGS',options=dict(gtol=1e-9))
    X=o.x.reshape(9,3)
    if o.fun<1e-10: res['zero' if np.abs(X).max()<1e-3 else ('orbit' if np.allclose(X[:3]@X[:3].T,2*np.eye(3),atol=1e-3) and np.linalg.det(X[:3])>0 and np.abs(X[3:]).max()<1e-3 else 'OTHER')]+=1
    else: res['positive local min']+=1
print("minimisation of U:",dict(res)); assert res['OTHER']==0
worst=9e9
for t in range(4000):
    X=rng.normal(size=(9,3))*(rng.uniform(size=(9,1))**6); 
    if t%2: X[:3]=np.diag(rng.uniform(.3,1,3)); X[3:]*=.05
    X*=np.sqrt(432)/np.linalg.norm(X)*rng.uniform(1,3); worst=min(worst,U(X.ravel())/(X**2).sum())
print("min U/|y|^2 found on |y|^2>=432:",round(worst,3),"(claimed >= 1/4)")
