"""Bounded exact controls for the radial Weyl-counting proof draft."""
from fractions import Fraction as F
from itertools import product, permutations
import json

def det(m):
    n = len(m)
    total = 0
    for p in permutations(range(n)):
        inversions = sum(p[i] > p[j] for i in range(n) for j in range(i+1,n))
        term = (-1)**inversions
        for i in range(n):
            term *= m[i][p[i]]
        total += term
    return total

def weight(s):
    a,b,c=s
    return a**6*b**6*c**6*(a-b)*(a+b)*(a-c)*(a+c)*(b-c)*(b+c)

def check():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    metric = pair = affine = 0
    triples = [(a,b,c) for a,b,c in product(range(1,8),repeat=3) if a>b>c]
    for a,b,c in triples:
        s=(a,b,c)
        jac = a**6*b**6*c**6
        for i,j in ((0,1),(0,2),(1,2)):
            x,y=s[i],s[j]
            block=[[y,-x],[-x,y]]
            determinant=det(block)
            assert abs(determinant)==x*x-y*y
            # The eigenvectors (1,1) and (1,-1) give the two singular factors.
            assert (y-x)**2*(y+x)**2==determinant**2
            jac *= abs(determinant)
            metric+=1
        assert jac==weight(s)>0
        assert weight(tuple(3*x for x in s))==3**24*weight(s)
        u=(b*c,a*c,a*b)
        assert det([[0,c,b],[c,0,a],[b,a,0]])==2*a*b*c
        assert u[0]*u[1]*u[2]==(a*b*c)**2
        assert u[1]*u[2]==a*a*u[0]
        assert u[0]*u[2]==b*b*u[1]
        assert u[0]*u[1]==c*c*u[2]
        pair+=1
    for x,y,t in product(triples,triples,(F(0),F(1,7),F(1,2),F(4,5))):
        z=tuple((1-t)*a+t*b for a,b in zip(x,y))
        assert weight(z)>0 and weight(z)>=(1-t)**24*weight(x)
        affine+=1
    # Exact count of a deliberately overinclusive set of grid floors for a
    # normalized comparison. E=m^4, h=m^-2. Constraints k1<=m^6 and
    # k1*k2<=m^6 with k1>=k2>=k3>=0. The actual low cells also constrain
    # other products and the norm. No numerical spectrum is computed.
    grids=[]
    for m in (1,2,3,4,6,8):
        M=m**6
        by_tail={r:0 for r in (1,2,4,8)}
        count=1
        for k in range(1,M+1):
            j=min(k,M//k)
            terms=(j+1)*(j+2)//2
            count+=terms
            for r in by_tail:
                if k>=r*m**3:
                    by_tail[r]+=terms
        # Split at m^3: use (1+j)^2<=2+2*j^2, then integral comparison.
        # Count <= 12*m^9 (generous constant).
        assert count<=12*m**9
        for r,a in by_tail.items():
            # r*m^3>=2 gives sum k^-2<=1/(r*m^3-1)<=2/(r*m^3).
            if r*m**3>=2:
                assert a<=2*M+F(4*m**9,r)
        grids.append({"m":m,"E":m**4,"majorant_cells":count,
                      "tail_majorant_cells":{str(r):v for r,v in by_tail.items()}})
    # Independent ordered-triple enumeration for small examples checks the
    # closed count of (k2,k3) choices.
    for m in (1,2):
        M=m**6
        direct=sum(1 for a in range(M+1) for b in range(a+1) for c in range(b+1) if a*b<=M)
        assert direct==next(x["majorant_cells"] for x in grids if x["m"]==m)
    # Negative control: the simpler bound by the unweighted enclosing cube
    # would count O(E^(9/2)) fine cells and cannot justify the stated rate.
    assert (8**6)**3 > 12*8**9
    return {"angular_blocks":metric,"product_change_of_variables":pair,
            "affine_factor_samples":affine,"grid_majorants":grids,
            "scope":"finite rational checks of formulas; no spectral computation"}
if __name__=="__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
