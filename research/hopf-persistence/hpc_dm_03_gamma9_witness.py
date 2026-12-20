"""HPC-DM-03: exact witness in the pinned BFSS Gamma9 Pauli-word convention.
Requires Python and SymPy. All certificate arithmetic is exact.
Source Gamma9 blob b9b8192055c70f0d001d7982669b9823c55562ed.
"""
import sympy as S
from itertools import combinations

I = S.eye(2)
J = S.Matrix([[0, 1], [-1, 0]])
X = S.Matrix([[0, 1], [1, 0]])
Z = S.diag(1, -1)
letters = dict(I=I, J=J, X=X, Z=Z)
words = "JIIJ JIJX JXJZ JZJZ JJIZ JJXX JJZX XIII ZIII".split()
G = [S.kronecker_product(*(letters[c] for c in w)) for w in words]
assert all(g.T == g for g in G)
assert all(G[i]*G[j]+G[j]*G[i] == (2*S.eye(16) if i == j else S.zeros(16))
           for i in range(9) for j in range(9))
B = {(i,j): G[i]*G[j] for i,j in combinations(range(9), 2)}
E = [S.eye(16)[:,i] for i in range(16)]
def biv(s,t):
    m = S.zeros(9)
    for (i,j), b in B.items():
        m[i,j] = (s.T*b*t)[0]
        m[j,i] = -m[i,j]
    return m

s,t,u,v = E[0], E[1], E[2], 2*(E[4]+E[8])
M = biv(s,t)+biv(u,v)
x = S.Symbol("x")
p = M.charpoly(x).as_expr()
assert S.expand(p-x*(x*x+1)*(x*x+9)*(x**4+14*x*x+29)) == 0
assert M.rank() == 8
assert biv(s,t).charpoly(x).as_expr() == S.expand(x*(x*x+1)**4)
assert biv(s,s) == S.zeros(9)
D = S.Matrix.hstack(*[S.Matrix([dm[i,j] for i,j in B])
    for changes in ([biv(e,t) for e in E], [biv(s,e) for e in E],
                    [biv(e,v) for e in E], [biv(u,e) for e in E])
    for dm in changes])
A = S.Matrix.hstack(*[S.Matrix.vstack(*(b*w for w in (s,t,u,v))) for b in B.values()])
assert D.rank() == 36
assert A.rank() == 36
print("M =", M)
print("characteristic polynomial =", S.factor(p))
print("differential rank =", D.rank(), "infinitesimal orbit rank =", A.rank())
print("PASS: exact witness and controls")
