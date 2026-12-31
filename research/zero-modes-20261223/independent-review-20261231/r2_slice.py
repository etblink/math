"""R2. (i) gauge substitution for the missing fast momenta; (ii) full charge assembled in the slice from the LITERAL tensors
against sqrt(h)E + D^s + R0 + h^(-1/2)R1 ; (iii) E^2 = omega*(N_b+N_f) + omega s*(neutral generator) at generic b, generic v."""
import numpy as np
from literal import *
rng=np.random.default_rng(11); r2=np.sqrt(2); J=ad(np.eye(3)[2])[:2,:2]      # q=e_2, fast colours 0,1 ; J=q x
eps3=eps.astype(float)
for trial in range(20):
    h=10**rng.uniform(0,4); m=rng.uniform(.2,3); e=rng.integers(9); b=rng.normal(size=9); b[e]=abs(b[e])+.2
    t=np.zeros((9,3)); t[:,:2]=rng.normal(size=(9,2)); t[e]=0; x=np.zeros((9,3)); x[:,2]=b; x+=t/np.sqrt(h)
    v=rng.normal(size=16); v/=np.linalg.norm(v); k,q,l=charge(v)
    A=lambda i: G[i]@v
    # (i)
    for a in range(2):
        w=np.append(J@np.eye(2)[a],0)/(r2*b[e]); aw=r2*ad(w); Y=x@aw.T
        want=np.outer(b/b[e],np.eye(3)[a]); want[:,2]-=t[:,a]/(np.sqrt(h)*b[e]); assert np.allclose(Y,want) and np.allclose(Y[e],np.eye(3)[a])
        M=np.zeros((3,3)); M[a,2]=1/b[e]; M[2,a]=-1/b[e]; assert np.allclose(aw,M)     # theta^t ad(w) theta=(2/b_e) th^a th^q
    # (ii) multiplier part: h sqrt2 q(x,x)+m l x  = sqrt h E_mult + slow mass + R0 bracket + h^-1/2 fast mass
    X=x.ravel(); full=(h*r2*np.einsum('sab,a,b->s',q,X,X)+m*l@X).reshape(16,3)
    Bv=lambda i,j: -G[i]@G[j]@v
    Em=np.zeros((16,3)); R0=np.zeros((16,3)); Ds=np.zeros((16,3)); R1=np.zeros((16,3))
    for i in range(9):
        Ds[:,2]+=m*s[i]*(G[i]@T@v)*b[i]; R1[:,:2]+=m*np.outer(s[i]*(G[i]@T@v),t[i,:2])
        for j in range(i+1,9):
            Em[:,:2]+=r2*np.outer(Bv(i,j),J@(b[i]*t[j,:2]-b[j]*t[i,:2])); R0[:,2]+=Bv(i,j)*r2*np.cross(t[i],t[j])[2]
    assert np.allclose(full,np.sqrt(h)*Em+Ds+R0+R1/np.sqrt(h))
    # derivative part: sum theta(A_i)p_i, momenta p_i^A=sqrt h p_t, p_e^A from (i): coefficients of p_t, p_b, and of theta theta^a theta^q
    ct=np.zeros((9,16)); 
    for i in range(9): ct[i]=(A(i)-b[i]/b[e]*A(e)) if i!=e else 0
    assert np.allclose(sum(b[i]*ct[i] for i in range(9)), sum(b[i]*A(i) for i in range(9))-(b@b)/b[e]*A(e))
    # (iii) in y=P_b t coordinates
    nb=np.linalg.norm(b); om=r2*nb; P=np.eye(9)-np.outer(b,b)/nb**2; bg=np.einsum('i,iab->ab',b/nb,G); sv=v@bg@v
    ky=np.zeros((32,18)); V=np.zeros((32,18))                       # theta_(beta,a) ; y_(i,a)
    for i in range(9):
        for a in range(2):
            ky[np.arange(16)*2+a,2*i+a]=A(i)
    ky=ky@np.kron(P,np.eye(2))
    assert np.allclose(np.einsum('ib,ij->jb',ct,P),np.einsum('jb,ji->ib',np.array([A(i) for i in range(9)]),P))   # E kinetic = A_i P p_y
    for i in range(9):
        for j in range(i+1,9):
            for a in range(2):
                for c in range(2):
                    V[np.arange(16)*2+c,2*j+a]+=r2*b[i]*Bv(i,j)*J[c,a]; V[np.arange(16)*2+c,2*i+a]-=r2*b[j]*Bv(i,j)*J[c,a]
    assert np.allclose(V@np.kron(P,np.eye(2)),V)
    assert np.allclose(ky.T@ky,np.kron(P,np.eye(2))) and np.allclose(V.T@V,om**2*np.kron(P,np.eye(2)))
    mix=ky.T@V                                                      # E^2 has p_y.(mix) y
    assert np.allclose(mix,om*sv*np.kron(P,J)) and abs(np.trace(mix))<1e-9
    Mm=ky@V.T; N=Mm-Mm.T                                            # -(i/2) theta^t N theta
    assert np.allclose(-N,om*np.kron(sv*np.eye(16)-bg,J))
print("slice decomposition and fast square verified at 20 random (h,m,e,b,t,v)")
