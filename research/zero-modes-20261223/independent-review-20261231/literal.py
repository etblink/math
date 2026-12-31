"""Literal SU(2) data read from the Lean source. Independent of the author's scripts.
Real label s=(beta,A) -> 3*beta+A ; boson label (i,A) -> 3*i+A.  Integers only; the factor
sqrt(2) of the structure constants is kept symbolic (quadratic multiplier q is in units sqrt(2) h)."""
import re, itertools, subprocess
from pathlib import Path
import numpy as np
ROOT = Path(__file__).resolve().parents[3]
SRC = ROOT/"lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean"
def _tab(name):
    t = SRC.read_text(); b = t[t.index("private def "+name+" :"):]
    b = b[:b.index("/--")]
    rows = re.findall(r"\|\s*\d+\s*=>\s*!\[([^\]]*)\]", b)
    a = np.array([[int(z) for z in r.replace("\n"," ").split(",")] for r in rows]); assert a.shape==(9,16); return a
P, S = _tab("perm"), _tab("sign")
G = np.zeros((9,16,16), int)
for i in range(9):
    for a in range(16): G[i,a,P[i,a]] = S[i,a]
I16 = np.eye(16,dtype=int)
for i in range(9):
    assert (G[i]==G[i].T).all()
    for j in range(9): assert (G[i]@G[j]+G[j]@G[i]==2*(i==j)*I16).all()
T = G[0]@G[1]@G[2]; s = np.array([2]*3+[-1]*6)
eps = np.zeros((3,3,3),int)
for p in itertools.permutations(range(3)): eps[p] = round(np.linalg.det(np.eye(3)[list(p)]))
def g2(i,j): return (G[i]@G[j]-G[j]@G[i])//2
def charge(v):
    """D_v=sum_alpha v_alpha Q_alpha + mass, Q_alpha literally AlgebraData.charge.
    returns kin[s,x], quad[s,x,x] (units sqrt2*h, NOT symmetrised), mass[s,x]"""
    v = np.asarray(v); k=np.zeros((48,27),v.dtype); q=np.zeros((48,27,27),v.dtype); l=np.zeros((48,27),v.dtype)
    for i in range(9):
        r = v@G[i]; L = s[i]*(G[i]@T@v)          # row convention of the Lean charge ; mass column L_i(v)
        for A in range(3): k[np.arange(16)*3+A,3*i+A]=r; l[np.arange(16)*3+A,3*i+A]=L
    for i in range(9):
        for j in range(9):
            if i==j: continue
            r = v@g2(i,j)
            for A,B,C in itertools.permutations(range(3)):
                q[np.arange(16)*3+A,3*i+B,3*j+C] += r*eps[A,B,C]      # times 1/2, applied below
    q2 = q+q.transpose(0,2,1)                                          # = 2 * symmetrised(q)
    return k, q2/4, l     # (1/2 f)(x x) symmetrised; entries are dyadic rationals, exact in double precision
def ad(w):  # units sqrt2 : (ad(w) z)_A = eps_ABC w_B z_C
    return np.einsum('abc,b->ac',eps,w)
def spin(F):                       # 4*S(F), S=(1/4) sum F_ij g_i g_j
    return np.einsum('ij,iab,jbc->ac',F,G,G)
def E(i,j):
    m=np.zeros((9,9),int); m[i,j]=1; m[j,i]=-1; return m
u2=np.array([1,0,0,0,1,0,0,0,0,0,-1,0,0,0,-1,0])  # 2u
