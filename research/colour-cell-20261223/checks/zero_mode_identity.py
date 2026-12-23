"""Exact check of J_ij = sum_alpha {Q_alpha, Lambda_alpha}, with {theta,theta} = 1, [x,p] = i,
Q_alpha = p_k^a (g^k theta^a)_alpha + (terms x x theta, matrices g^{kl}),  Lambda_alpha = x_m^a (M^m theta^a)_alpha,
M^m = (1/16)(d_mi g^j - d_mj g^i) + (1/56) g^{ijm}.  For fields linear in theta the anticommutator is
  x_m p_k tr(g^k^T M^m)  -  i theta (sum_k g^k^T M^k) theta  +  x x x tr(g^{kl}^T M^m),
so three finite matrix facts are equivalent to the identity. Integer arithmetic (everything times 112)."""
import numpy as np
from itertools import product
I=np.eye(2,dtype=int); X=np.array([[0,1],[1,0]]); Zz=np.array([[1,0],[0,-1]]); E=np.array([[0,1],[-1,0]])
def k(*a):
    r=np.eye(1,dtype=int)
    for b in a: r=np.kron(r,b)
    return r
o=[k(E,I,X),k(E,I,Zz),k(X,E,I),k(Zz,E,I),k(I,X,E),k(I,Zz,E),k(E,E,E)]
g=[np.kron(E,a) for a in o]+[np.kron(X,np.eye(8,dtype=int)),np.kron(Zz,np.eye(8,dtype=int))]
Id=np.eye(16,dtype=int)
for a,b in product(range(9),repeat=2):
    assert (g[a]@g[b]+g[b]@g[a]==2*(a==b)*Id).all()
assert all((x==x.T).all() for x in g)
bad=0
for i,j in product(range(9),repeat=2):
    if i==j: continue
    M=[7*((m==i)*g[j]-(m==j)*g[i])+(2*g[i]@g[j]@g[m] if m not in(i,j) else 0*Id) for m in range(9)]   # 112 M
    for m,l in product(range(9),repeat=2):
        bad+= int(np.trace(g[l].T@M[m]))!=112*((m==i)*(l==j)-(m==j)*(l==i))
    S=sum(g[m].T@M[m] for m in range(9)); bad+= not (S==28*(g[i]@g[j])).all()       # = (1/4) g^{ij}
    for a,b,m in product(range(9),repeat=3):
        if a<b: bad+= int(np.trace((g[a]@g[b]).T@M[m]))!=0
print('gamma algebra ok; violations of the three trace/matrix facts over all 72 ordered pairs (i,j):',bad)
bad=sum(not ((g[m]@(g[i]@g[j])-(g[i]@g[j])@g[m])==2*((m==i)*g[j]-(m==j)*g[i])).all() for i,j,m in product(range(9),repeat=3) if i!=j)
print('rotation covariance [J_ij,Q] = (i/2) g^{ij} Q, matrix fact violations:',bad)
