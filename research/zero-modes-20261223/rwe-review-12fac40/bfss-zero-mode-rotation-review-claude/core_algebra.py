"""Independent exact check of the zero-mode argument's operator identities.

Relative SU(2): 27 coordinates x_k^A, 27 derivatives, 48 self-adjoint theta_a^A with {theta,theta} = 1.
Every operator is a polynomial in the full Weyl-Clifford algebra, kept in normal order (x, d, theta), so nothing is
reduced to traces by hand and the cubic (potential) part of the charge is included. The gamma matrices are built from
octonion multiplication, not copied from the reviewed script. The coupling g is a formal variable: the Lean charge has
structure constants f = sqrt(2) eps, i.e. g = sqrt(2). Coefficients are dyadic or small integers, exact in binary floats.

Charge (Lean `AlgebraData.charge`): Q_a = -i g^k_ab theta_b^A d_kA + (1/2) f_ABC (g^kl)_ab theta_b^A x_k^B x_l^C.
Run: python3 -I core_algebra.py            (standard library only, about 20 seconds)
"""
import itertools, sys, time

# ---------- gamma matrices from octonions ----------
FANO = [(1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)]
def octo():
    m = {(0,k):(k,1) for k in range(8)}; m.update({(k,0):(k,1) for k in range(8)})
    for k in range(1,8): m[k,k] = (0,-1)
    for t in FANO:
        for a,b,c in (t,(t[1],t[2],t[0]),(t[2],t[0],t[1])): m[a,b]=(c,1); m[b,a]=(c,-1)
    return m
def gammas():
    m = octo(); G = []
    for k in range(8):
        g = [[0]*16 for _ in range(16)]
        for col in range(8):
            r,s = m[k,col]; g[r][8+col] = s; g[8+col][r] = s
        G.append(g)
    G.append([[(1 if r<8 else -1)*(r==c) for c in range(16)] for r in range(16)])
    return G
def mm(a,b): return [[sum(a[r][k]*b[k][c] for k in range(16) if a[r][k]) for c in range(16)] for r in range(16)]
def lin(*t): return [[sum(c*m[r][s] for c,m in t) for s in range(16)] for r in range(16)]
ID = [[int(r==c) for c in range(16)] for r in range(16)]
G = gammas()
for i,j in itertools.product(range(9),repeat=2):
    assert lin((1,mm(G[i],G[j])),(1,mm(G[j],G[i])))==lin((2*(i==j),ID))
assert all(g[r][c]==g[c][r] for g in G for r in range(16) for c in range(16))
G2 = {(i,j):mm(G[i],G[j]) for i,j in itertools.product(range(9),repeat=2) if i!=j}

# ---------- operators: dict (g-power, x-exps, d-exps, theta-mask) -> coefficient ----------
B = 4                                   # bits per exponent
def xi(k,A): return 1 << (B*(3*k+A))
def th(a,A): return 1 << (3*a+A)
def add(*ts):
    o = {}
    for c,P in ts:
        for k,v in P.items():
            w = o.get(k,0)+c*v
            if w: o[k]=w
            else: o.pop(k,None)
    return o
def exps(e):
    out=[]; n=0
    while e:
        if e&15: out.append((n,e&15))
        e>>=B; n+=1
    return out
def thmul(s,t):
    sign=1; r=s
    while t:                            # move the generators of t one by one into place
        b=t&-t; t^=b
        if bin(r & ~(2*b-1)).count('1')&1: sign=-sign
        if r&b: sign*=0.5               # theta^2 = 1/2
        r^=b
    return sign,r
_cache={}
def tm(s,t):
    k=(s,t)
    if k not in _cache: _cache[k]=thmul(s,t)
    return _cache[k]
def binom(n,k):
    r=1
    for j in range(k): r=r*(n-j)//(j+1)
    return r
def contract(d,x):
    """d^b x^c = sum of coefficient * x^(c-k) d^(b-k); returns (coefficient, amount removed)."""
    terms=[(1,0)]
    if d and x:
        for n,b in exps(d):
            c=(x>>(B*n))&15
            if c:
                new=[]
                for co,rem in terms:
                    f=1
                    for k in range(min(b,c)+1):
                        new.append((co*binom(b,k)*f, rem+(k<<(B*n)))); f*=c-k
                terms=new
    return terms
def mul(P,R):
    o={}
    for (g1,x1,d1,s1),v1 in P.items():
        for (g2,x2,d2,s2),v2 in R.items():
            sg,s=tm(s1,s2); v=v1*v2*sg
            for co,rem in (contract(d1,x2) if d1 and x2 else ((1,0),)):
                k=(g1+g2,x1+x2-rem,d1+d2-rem,s); w=o.get(k,0)+v*co
                if w: o[k]=w
                else: o.pop(k,None)
    return o
def comm(P,R): return add((1,mul(P,R)),(-1,mul(R,P)))
def acomm(P,R): return add((1,mul(P,R)),(1,mul(R,P)))

EPS=[(0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(2,1,0,-1),(1,0,2,-1)]
def charge(a,colours=3,potential=True):
    t=[]
    for k in range(9):
        for b in range(16):
            if G[k][a][b]:
                for A in range(colours): t.append((-1j*G[k][a][b],{(0,0,xi(k,A),th(b,A)):1}))
    if potential:
        for (k,l),M in G2.items():
            for b in range(16):
                if M[a][b]:
                    for A,Bc,C,e in EPS: t.append((0.5*e*M[a][b],{(1,xi(k,Bc)+xi(l,C),0,th(b,A)):1}))
    return add(*t)
def J(i,j,colours=3,spin=-0.25):
    t=[]
    for A in range(colours):
        t+=[(-1j,{(0,xi(i,A),xi(j,A),0):1}),(1j,{(0,xi(j,A),xi(i,A),0):1})]
        for a in range(16):
            for b in range(16):
                if G2[i,j][a][b]:
                    sg,m=tm(th(a,A),th(b,A)); t.append((1j*spin*G2[i,j][a][b]*sg,{(0,0,0,m):1}))
    return add(*t)
def lam_mats(i,j,c1=7,c3=2):
    """112 * M^m: 7 (d_mi g^j - d_mj g^i) + 2 g^{ijm}"""
    return [lin((c1*(m==i),G[j]),(-c1*(m==j),G[i])) if m in (i,j) else lin((c3,mm(G2[i,j],G[m]))) for m in range(9)]
def Lam(a,i,j,colours=3,**kw):
    return add(*[(M[a][b],{(0,xi(m,A),0,th(b,A)):1}) for m,M in enumerate(lam_mats(i,j,**kw))
                 for b in range(16) if M[a][b] for A in range(colours)])
def r2(colours=3): return add(*[(1,{(0,2*xi(k,A),0,0):1}) for k in range(9) for A in range(colours)])

def main():
    t0=time.time(); ok=True
    def rep(name,good):
        nonlocal ok; ok&=bool(good); print(('ok   ' if good else 'FAIL ')+name,f'[{time.time()-t0:.0f}s]',flush=True)
    Q=[charge(a) for a in range(16)]
    pairs=list(itertools.combinations(range(9),2))
    # 1. the anticommutator identity, all planes
    bad=[]
    for i,j in pairs:
        S=add(*[(1,acomm(Q[a],Lam(a,i,j))) for a in range(16)])
        if add((1,S),(-112,J(i,j))): bad.append((i,j))
    rep(f'J_ij = sum_a {{Q_a, Lambda_a}} on the full core, no gauge condition used, {len(pairs)} planes',not bad)
    # 2. covariance of Q (kinetic and cubic parts) and of Lambda with the same coefficients
    badQ=badL=0
    for i,j in pairs:
        Jij=J(i,j)
        L=[Lam(a,i,j) for a in range(16)]
        for a in range(16):
            row=[(0.5j*G2[i,j][a][b],b) for b in range(16) if G2[i,j][a][b]]
            badL+=bool(add((1,comm(Jij,L[a])),*[(-c,L[b]) for c,b in row]))
            if (i,j) in ((0,1),(0,8),(3,8),(4,6),(7,8)) or a==0:
                badQ+=bool(add((1,comm(Jij,Q[a])),*[(-c,Q[b]) for c,b in row]))
        badL+=bool(comm(Jij,r2()))
    rep('[J_ij, Q_a] = sum_b (i/2)(g^ij)_ab Q_b, cubic part included (a = 0 in all planes, all a in five)',not badQ)
    rep('[J_ij, Lambda_a] = sum_b (i/2)(g^ij)_ab Lambda_b and [J_ij, |x|^2] = 0, all planes, all a',not badL)
    # 3. size of Lambda: sum_a Lambda_a^2 is the scalar (|x_i|^2+|x_j|^2)/32 + sum_other |x_k|^2/392 <= |x|^2/32
    bad=0
    for i,j in pairs:
        S=add(*[(1,mul(l,l)) for l in (Lam(a,i,j) for a in range(16))])
        want=add(*[(112**2*(1/32 if k in (i,j) else 1/392),{(0,2*xi(k,A),0,0):1}) for k in range(9) for A in range(3)])
        bad+=any(abs(v)>1e-9 for v in add((1,S),(-1,want)).values())
    rep('sum_a Lambda_a^2 = (|x_i|^2+|x_j|^2)/32 + sum_{k other}|x_k|^2/392',not bad)
    # 4. squares: 16 H = sum Q_a^2; Q_a^2 - H is proportional to the gauge generator
    H16=add(*[(1,mul(q,q)) for q in Q])
    kin={k:v for k,v in H16.items() if k[2]}
    rep('sum_a Q_a^2 = 16 (|p|^2/2 + terms without derivatives)',
        kin=={(0,0,2*xi(k,A),0):-8 for k in range(9) for A in range(3)})
    def gauge(A):
        t=[]
        for a,b,c,e in EPS:
            if a==A:
                t+=[(-1j*e,{(1,xi(k,b),xi(k,c),0):1}) for k in range(9)]
                for s in range(16):
                    sg,m=tm(th(s,b),th(s,c)); t.append((-0.5j*e*sg,{(1,0,0,m):1}))
        return add(*t)
    Gau=[gauge(A) for A in range(3)]
    xG=[add(*[(1,mul({(0,xi(k,A),0,0):1},Gau[A])) for A in range(3)]) for k in range(9)]
    signs=set(); bad=0
    for a,b in [(a,a) for a in range(16)]+[(0,8),(0,9),(1,12),(3,15),(2,5)]:
        P=acomm(Q[a],Q[b]); P=add((1,P),(-(a==b)/8,H16))
        fits=[s for s in (2,-2) if not add((1,P),*[(-s*G[k][a][b],xG[k]) for k in range(9) if G[k][a][b]])]
        bad+=not fits
        if P: signs|=set(fits)
    rep(f'{{Q_a,Q_b}} = 2 d_ab H + s g^k_ab x_k.G with one sign s={sorted(signs)} (all a=b, five a!=b)',not bad and len(signs)==1)
    rep('control: Q_0^2 != H off the gauge-invariant space',bool(add((1,mul(Q[0],Q[0])),(-1/16,H16))))
    # 5. the integrated identity behind the a priori estimate, one colour, p = 3 + |x|^2 in place of chi^2
    q=[charge(a,1,False) for a in range(16)]; p=add((3,{(0,0,0,0):1}),(1,r2(1))); bad=0
    for i,j in ((0,8),(2,5)):
        j1=J(i,j,1); L=[Lam(a,i,j,1) for a in range(16)]; pj=mul(p,j1)
        R=add(*[(1,x) for a in range(16) for x in
                (mul(mul(j1,comm(p,q[a])),L[a]), mul(mul(q[a],L[a]),pj), mul(mul(j1,p),mul(L[a],q[a])))])
        bad+=bool(add((112,mul(j1,pj)),(-1,R)))
    rep('J p J = sum_a ( J[p,Q_a]Lambda_a + Q_a Lambda_a p J + J p Lambda_a Q_a )',not bad)
    # 6. negative controls: each must break the identity
    i,j=0,8
    def holds(**kw):
        s=kw.pop('spin',-0.25)
        return not add(*[(1,acomm(Q[a],Lam(a,i,j,**kw))) for a in range(16)],(-112,J(i,j,spin=s)))
    rep('controls: opposite spin sign, no rank-three term, wrong rank-three sign or weight all fail',
        holds() and not (holds(spin=0.25) or holds(c3=0) or holds(c3=-2) or holds(c3=1)))
    # 7. comparison with the printed operators
    #    Hasler-Hoppe: b = (x_u g^v - x_v g^u)/16, c = x_w g^w g^{uv}/16, a = (5b+2c)/7
    #    September 24 preprint: P_m(F) = (1/16) F_jm g^j + (1/112) F_jk g^{mjk}, F_ji = 1 = -F_ij; matrix is P_m^T
    bad=0
    for i,j in pairs:
        M=lam_mats(i,j)
        for m in range(9):
            b=lin((m==i,G[j]),(-(m==j),G[i])); c=mm(G[m],G2[i,j])
            bad+= lin((5,b),(2,c))!=M[m]                                   # 112 a = 5*(16 b) + 2*(16 c)
            P=lin((7*(m==i),G[j]),(-7*(m==j),G[i]),(-2*(m not in (i,j)),mm(G[m],G2[i,j])))
            bad+= [list(r) for r in zip(*P)]!=M[m]
    rep('Lambda equals the Hasler-Hoppe operator (5b+2c)/7 and the September 24 preprint operator',not bad)
    print('ALL PASS' if ok else 'FAILURES'); print('python',sys.version.split()[0]); return 0 if ok else 1
if __name__=='__main__': sys.exit(main())
