"""Exact checks behind AUDIT section 2 (integers and fractions only). G = g^i g^j, X = sum_m g^m x_m, c = (i/2) G.

(a) compact form  M^m = (9 g^m G - 5 G g^m)/224  of the operator Lambda = x_m M^m theta
(b) the three matrix facts of J = sum {Q, Lambda} from the compact form
(c) c is Hermitian; the two c-terms of the estimate cancel for Hermitian c and NOT for a real antisymmetric c
(d) sum Lambda^2 weights 1/32, 1/392; sum over the 36 planes 9/28 |x|^2; sum [Q,h]*[Q,h] = 8 |grad h|^2
(e) smallest Casimir c2 over nontrivial types"""
import contextlib, io, os, runpy, itertools, numpy as np
from fractions import Fraction as F
from itertools import product
HERE=os.path.dirname(os.path.abspath(__file__))
with contextlib.redirect_stdout(io.StringIO()):
    g=runpy.run_path(os.path.join(HERE,'..','..','colour-cell-20261223','checks','zero_mode_identity.py'))['g']
g=[x.astype(np.int64) for x in g]; Id=np.eye(16,dtype=np.int64); R=range(9); tr=np.trace
planes=[(i,j) for i,j in product(R,R) if i!=j]
bad=dict(a=0,b=0,c=0,d=0); plane_sum=[F(0)]*9
for i,j in planes:
    G=g[i]@g[j]
    M=[9*g[m]@G-5*G@g[m] for m in R]                                                   # 224 M
    for m in R:
        old=14*((m==i)*g[j]-(m==j)*g[i])+(4*G@g[m] if m not in(i,j) else 0*Id)
        bad['a']+=not (M[m]==old).all()
    bad['b']+=not (sum(g[m]@M[m] for m in R)==56*G).all()
    for k,m in product(R,R):
        bad['b']+=tr(g[k]@M[m])!=224*((m==i)*(k==j)-(m==j)*(k==i))
        for l in R:
            if k<l: bad['b']+=tr((g[k]@g[l]).T@M[m])!=0
    for m,n in product(R,R):                                                            # sum_a L_a^2 = 1/2 tr(M^mT M^n) x_m x_n
        want=F(0) if m!=n else (F(1,32) if m in(i,j) else F(1,392))
        bad['d']+=F(int(tr(M[m].T@M[n])),2*224*224)!=want
        if m==n and i<j: plane_sum[m]+=want
    # c-terms: sum_ab ( -conj(c_ab) + c_ba ) <h Q_b f, L_a f>;  c = i*s*G/2 (s=1) versus real c = G/2
    cr=G; bad['c']+=not ((cr.T==-cr).all())                                             # -conj(iG/2)+ (iG/2)^T = i(G+G^T)/2 = 0
    bad['c']+=not ((G+G.T)==0).all(); ctrl=(-G+G.T); bad['c']+= (ctrl==0).all()          # control must not vanish
print('violations',bad); print('weights summed over 36 planes:',set(map(str,plane_sum)))
print('sum_a [Q_a,h]*[Q_a,h]: (1/2)tr(g^k g^l) =',{int(tr(g[k]@g[l]))//2 for k in R for l in R if k==l},'diag,',{int(tr(g[k]@g[l]))//2 for k in R for l in R if k!=l},'off')
c2=lambda l:sum(x*(x+9-2*(n+1)) for n,x in enumerate(l))
T=[tuple(F(2*a+s,2) for a in t) for s in(0,1) for t in product(range(4),repeat=4) if t[0]>=t[1]>=t[2]>=t[3]]
print('three smallest c2 over nontrivial types:',[(str(c2(l)),'('+','.join(map(str,l))+')') for l in sorted((l for l in T if any(l)),key=c2)[:3]])
