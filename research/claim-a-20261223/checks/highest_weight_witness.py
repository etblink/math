# Exact check: P = (3x3 minor)(2x2 minor) of z_k = x_{2k-1}+i x_{2k} is a highest-weight vector of weight (2,2,1), in the sign conventions of the Lean files.
import sympy as sp
x=sp.Matrix(9,3,lambda i,a: sp.Symbol(f"x{i}{a}")); I=sp.I
def J(i,j,f): return sum(-I*(x[i,a]*sp.diff(f,x[j,a])-x[j,a]*sp.diff(f,x[i,a])) for a in range(3))
z=sp.Matrix(3,3,lambda k,a: x[2*k,a]+I*x[2*k+1,a]); P=sp.expand(z.det()*z[:2,:2].det())
E=sp.expand
print("weights",[sp.simplify(E(J(2*k,2*k+1,P))/P) for k in range(4)])
print("raise ok",all(E(J(0,k,P)+I*J(1,k,P))==0 for k in range(2,9)))
# control: a vector that is not of highest weight but has J23+J45=3
Q=E((x[2,0]+I*x[3,0])**3); print("control N",sp.simplify(E(J(2,3,Q)+J(4,5,Q))/Q),"raise ok",all(E(J(0,k,Q)+I*J(1,k,Q))==0 for k in range(2,9)))
