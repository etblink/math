"""Sign of the colour half turn on the frozen ground state (used in Claim B; not computed in either review).

Half turn W about e_2: colour 1 -> -1, 3 -> -3 (n = e_1). On 16 colour triplets of Majoranas ({theta,theta}=1),
W = prod_alpha (2 theta_3^alpha theta_1^alpha) up to (+-1)^16 = Gamma_1 Gamma_3, Gamma_c = 2^8 theta_c^1 ... theta_c^16
(reordering sign (-1)^(16*15/2) = +1). Gamma_1 acts on the 256 light states, Gamma_3 on the heavy ones.
Omega(u) = lowest state of i theta_2 g^u theta_3; Omega(-u) := D_R Omega(u), R in Spin(9) the turn by pi taking u to -u
(well defined: Omega(u) is Spin(8)_u invariant). Then W (v x Omega(u)) = s * (Gamma_1 v) x Omega(-u).
Required for Claim B: s * Gamma_1 = +1 on 44+84 (integer spin) and -1 on 128 (half-integer spin)."""
import numpy as np, contextlib, io, runpy, os
with contextlib.redirect_stdout(io.StringIO()):
    g=runpy.run_path(os.path.join(os.path.dirname(os.path.abspath(__file__)),'zero_mode_identity.py'))['g']
def maj(psi,j):
    """Jordan-Wigner Majorana number j (2q -> X_q, 2q+1 -> Y_q with Z string), squared to 1, on a 2^n vector."""
    n=int(np.log2(psi.size)); q=j//2; i=np.arange(psi.size); b=(i>>q)&1
    low=i&((1<<q)-1); par=np.zeros(psi.size,int)
    for r in range(q): par^=(low>>r)&1
    amp=(1-2*par)*(1 if j%2==0 else 1j*(1-2*b)); out=np.empty(psi.size,complex); out[i^(1<<q)]=amp*psi; return out
# light: Gamma_1 against the fermion number carried by the spin (integer or half-integer eigenvalues of S_12)
D=256; basis=np.eye(D,dtype=complex); th=[np.array([maj(basis[:,k],j) for k in range(D)]).T/np.sqrt(2) for j in range(16)]
G1=np.eye(D,dtype=complex)
for t in th: G1=G1@(np.sqrt(2)*t)
g12=g[0]@g[1]; S=-0.25j*sum(int(g12[a,b])*th[a]@th[b] for a in range(16) for b in range(16) if g12[a,b])
rot=np.linalg.matrix_power(np.eye(D),1); w,v=np.linalg.eigh(S); rot=v@np.diag(np.exp(2j*np.pi*w))@v.conj().T
assert np.allclose(G1@G1,np.eye(D)) and np.allclose(rot@rot,np.eye(D))
light=np.trace(G1@rot).real/D; assert np.isclose(abs(light),1); light=round(light)
print('Gamma_1 =',light,'* (+1 on integer spin, -1 on half-integer spin); dimensions',int(round((D+np.trace(rot).real)/2)),int(round((D-np.trace(rot).real)/2)))
# heavy: colour 2 -> Majorana 2 alpha, colour 3 -> 2 alpha + 1; u = e_9 with g^9 diagonal
d=np.diag(g[8]); assert (g[8]==np.diag(d)).all(); n=2**16
def omega(sgn):   # 2 i theta_2 theta_3 = i X Y = -Z ; lowest state of sum d_alpha i theta_2 theta_3 has -Z d = -1
    k=sum(1<<a for a in range(16) if d[a]*sgn==-1); p=np.zeros(n,complex); p[k]=1; return p
def energy(p): return sum(int(d[a])*np.vdot(p,0.5j*maj(maj(p,2*a+1),2*a)) for a in range(16)).real
for coupling in(1,-1):
    Om=omega(coupling); assert np.isclose(coupling*energy(Om),-8)
    gw=g[7]@g[8]
    def turn(p,sg,times=1):   # exp(sg*(pi/4)*sum_c theta_c g^{89} theta_c)
        for _ in range(times):
            for c in(0,1):
                for a in range(16):
                    for b in range(a+1,16):
                        if gw[a,b]: p=(p+sg*int(gw[a,b])*maj(maj(p,2*b+c),2*a+c))/np.sqrt(2)
        return p
    Omm=turn(Om,1); assert np.isclose(coupling*energy(Omm),8)            # it is the ground state for -u
    assert np.allclose(Omm,turn(Om,-1)) and np.allclose(turn(Om,1,2),Om)  # section independent of the path
    G=Om
    for a in reversed(range(16)): G=maj(G,2*a+1)
    s=np.vdot(Omm,G); assert np.isclose(abs(s),1); s=round(s.real)
    print('coupling sign',coupling,': s =',s,' -> W acts on 44+84 with',s*light,'and on 128 with',-s*light)
