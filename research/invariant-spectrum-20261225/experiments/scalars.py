"""Check the scalar identities used for the trial functions, at random 9x3 matrices, with exact rational arithmetic."""
from sympy import Matrix, symbols, Rational, diff
import random
random.seed(1)
X=Matrix(9,3,lambda i,a: symbols(f'x{i}{a}'))
Mx=X.T*X; tr=Mx.trace(); V=((tr**2-(Mx*Mx).trace())/2).expand()
xs=list(X); gV=[diff(V,v) for v in xs]; lap=sum(diff(g,v) for g,v in zip(gV,xs))
for _ in range(3):
    sub={v:Rational(random.randint(-9,9),random.randint(1,5)) for v in xs}
    m=Mx.subs(sub); t=m.trace(); v=V.subs(sub)
    cross=sum((X[i,:].cross(X[j,:])).dot(X[i,:].cross(X[j,:])).subs(sub) if False else sum(c**2 for c in Matrix(X[i,:]).cross(Matrix(X[j,:])).subs(sub)) for i in range(9) for j in range(i))
    print('V = sum|xi x xj|^2:',v==cross,'; lap V = 32|x|^2:',lap.subs(sub)==32*t,'; |grad V|^2 = 4|x|^2 V + 12 det:',sum(g.subs(sub)**2 for g in gV)==4*t*v+12*m.det(),
          '; x.grad V = 4V:',sum(g.subs(sub)*sub[y] for g,y in zip(gV,xs))==4*v,'; 0<=3|x|^2 det<=V^2:',0<=3*t*m.det()<=v*v,'; 3V<=|x|^4:',3*v<=t**2)
