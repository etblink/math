"""Exact check of the pointwise Hamiltonian, independent of the Lean averaging argument.

Q_a is expanded from the definition of `charge` in Core.lean as a polynomial differential operator with coefficients in
the Clifford algebra: theta = psi/sqrt2, psi^2 = 1, structure constant sqrt2*eps, gammaTwo = (1/2)[g_i, g_j].
Then Q_a = (1/sqrt2)(-i K_a + (sqrt2/2) P_a) with integer K_a, P_a, so
Q_a^2 = -(1/2) K_a^2 - i (sqrt2/4)(K_a P_a + P_a K_a) + (1/4) P_a^2.  All arithmetic is on integers."""
import re, itertools, collections
import numpy as np
K='/home/claude/repos/math/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/'
t=open(K+'SU2RealGammaProbe.lean').read()
def table(name):
    b=t[t.index('private def '+name):]; b=b[:b.index('/--',10)] if '/--' in b[10:] else b
    return [[int(v) for v in re.findall(r'-?\d+',m)] for m in re.findall(r'!\[([^\]]*)\]',b)][:9]
perm,sign=table('perm'),table('sign')
g=np.zeros((9,16,16),int)
for k in range(9):
    for a in range(16): g[k,a,perm[k][a]]=sign[k][a]
eps={(0,1,2):1,(1,2,0):1,(2,0,1):1,(0,2,1):-1,(2,1,0):-1,(1,0,2):-1}
# an operator: {(psi word, x word, derivative word): integer}, words sorted, x to the left of the derivatives
def clifford(u,v):
    s,w=1,list(u)
    for c in v:
        k=len(w)
        while k and w[k-1]>c: k-=1
        s*=(-1)**(len(w)-k)
        if k and w[k-1]==c: del w[k-1]
        else: w.insert(k,c)
    return s,tuple(w)
def mul(A,B):
    R=collections.Counter()
    for (p,x,d),a in A.items():
        for (q,y,e),b in B.items():
            s,w=clifford(p,q); c=a*b*s
            assert len(d)<=1
            R[w,tuple(sorted(x+y)),tuple(sorted(d+e))]+=c
            if d:
                for k in range(len(y)):
                    if y[k]==d[0]: R[w,tuple(sorted(x+y[:k]+y[k+1:])),e]+=c
    return R
def add(*T):
    R=collections.Counter()
    for c,A in T:
        for k,a in A.items(): R[k]+=c*a
    return {k:v for k,v in R.items() if v}
X=lambda i,A:3*i+A
Y_=lambda b,A:3*b+A
def charge(a):
    kin=collections.Counter(); pot=collections.Counter()
    for i in range(9):
        for b in range(16):
            if g[i,a,b]:
                for A in range(3): kin[(Y_(b,A),),(),(X(i,A),)]+=int(g[i,a,b])
    for i in range(9):
        for j in range(9):
            m=(g[i]@g[j]-g[j]@g[i])//2
            for b in range(16):
                if m[a,b]:
                    for (A,B,C),e in eps.items(): pot[(Y_(b,A),),tuple(sorted((X(i,B),X(j,C)))),()]+=e*int(m[a,b])
    return add((1,kin)),add((1,pot))
kk,mix,pp=[],[],[]
for a in range(16):
    k,p=charge(a); kk.append(add((1,mul(k,k)))); pp.append(add((1,mul(p,p)))); mix.append(add((1,mul(k,p)),(1,mul(p,k))))
lap={((),(),(m,m)):1 for m in range(27)}
print('K_a^2 = Laplacian for every charge:',all(k==lap for k in kk))
V=collections.Counter()
for i in range(9):
    for j in range(i):
        for A,B in ((0,1),(1,2),(2,0)):       # |x_i cross x_j|^2
            V[(),tuple(sorted((X(i,A),X(j,B),X(i,A),X(j,B)))),()]+=1
            V[(),tuple(sorted((X(i,B),X(j,A),X(i,B),X(j,A)))),()]+=1
            V[(),tuple(sorted((X(i,A),X(j,B),X(i,B),X(j,A)))),()]-=2
print('average of P_a^2/4 = V:',add(*((1,p) for p in pp))==add((64,V)))
# Lean: Y = (I/2) sum K_rs theta_r theta_s, K_rs = - sum_{j,C} sqrt2 eps(s2,r2,C) x_jC g_j(r1,s1);  theta theta = psi psi/2
# so Y = -i (sqrt2/4) Z with Z = sum eps(s2,r2,C) x_jC g_j(r1,s1) psi_r psi_s
Z=collections.Counter()
for (s2,r2,C),e in eps.items():
    for j in range(9):
        for r1 in range(16):
            s1=perm[j][r1]; c,w=clifford((Y_(r1,r2),),(Y_(s1,s2),)); Z[w,(X(j,C),),()]+=c*e*sign[j][r1]
print('average of K_a P_a + P_a K_a = Z, so the mixed term is Y:',add(*((1,m) for m in mix))==add((16,Z)))
# single charge minus the average: a combination of gauge generators
def gauge(C):
    R=collections.Counter()
    for (c,A,B),e in eps.items():
        if c==C:
            for j in range(9): R[(),(X(j,A),),(X(j,B),)]+=4*e
            for b in range(16):
                s,w=clifford((Y_(b,A),),(Y_(b,B),)); R[w,(),()]+=e*s
    return R
one=lambda m:{((),(m,),()):1}
for lam in (-2,-1,-.5,.5,1,2):
    ok=True
    for a in range(16):
        G=add(*((int(4*lam*g[i,a,a]),mul(one(X(i,C)),gauge(C))) for i in range(9) for C in range(3) if g[i,a,a]))
        if add((16,mix[a]),(-1,add(*((1,m) for m in mix))))!=add((4,G)): ok=False
    if ok: print('K_a P_a + P_a K_a - Z = %g * sum_iC g_i(a,a) x_iC G_C, G_C = sum eps_CAB(4 x_jA d_jB + psi_A psi_B): every charge'%lam)
for a in range(16):
    if add((4,pp[a]))!=add((16,V)): print('P_a^2 differs from 4V at charge',a); break
else: print('P_a^2 = 4V for every charge')
