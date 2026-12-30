"""Same full Y spectrum and twelve moments with no zero weight.
Search choices fixed in advance of exact verification. Standard library only.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import hashlib
import json

if not __debug__:
    raise RuntimeError("Assertions required")

def orbit(a,b):
    # r,s are distinct labelled roots of z^3-980z-1920. Average over ordered pairs.
    p = [3,0,1960]
    for j in range(3,13):
        p.append(980*p[j-2]+1920*p[j-3])
    return [F(sum(comb(n,i)*a**i*(-b)**(n-i)*(p[i]*p[n-i]-p[n])
                  for i in range(n+1)),6*2**(n//2)) for n in range(0,13,2)]


def solve(nodes,target):
    columns = [orbit(a,b) for a,b in nodes]
    M = [list(row)+[t] for row,t in zip(zip(*columns),target,strict=True)]
    for i in range(7):
        pivot = next(j for j in range(i,7) if M[j][i])
        M[i],M[pivot] = M[pivot],M[i]
        M[i] = [x/M[i][i] for x in M[i]]
        for j in range(7):
            if i != j:
                M[j] = [x-M[j][i]*y for x,y in zip(M[j],M[i])]
    w = [row[-1] for row in M]
    assert sum(w) == 1 and all(t > 0 for t in w)
    assert [sum(x*y for x,y in zip(w,row)) for row in zip(*columns)] == target
    return list(map(str,w))


def main():
    prior = Path(__file__).with_name("receipt.json").read_bytes()
    assert hashlib.sha256(prior).hexdigest() == "41ff076aa9497e4d79023eecc45532e85aa237c023a4c7c9e4c2a296859331df"
    # All roots are real and nonzero. No rational root of this monic integer cubic.
    assert 4*980**3 > 27*1920**2
    assert all(r**3-980*r-1920 != 0 for r in range(-1920,1921))
    choices = [[(1,1),(2,2),(4,0),(5,0),(6,0),(7,1),(8,0)],
               [(1,1),(2,1),(2,2),(4,0),(5,2),(6,0),(7,1)]]
    output = []
    for case,nodes in zip(json.loads(prior)["cases"],choices,strict=True):
        assert all(0 <= b <= a and a > 0 and a+b <= 8 for a,b in nodes)
        assert case["charpoly"] == [1,0,-980,-1920]
        w = solve(nodes,[F(1)]+list(map(F,case["seed_Y_even"])))
        output.append(dict(x=case["x"],nodes=nodes,weights=w))
    print(json.dumps(output,indent=2))


if __name__ == "__main__":
    main()
