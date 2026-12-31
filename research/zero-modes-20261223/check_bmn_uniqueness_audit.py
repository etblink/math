#!/usr/bin/env python3
"""Finite SU(2) review. Standard library only. No claim about operator domains."""
import argparse
import hashlib
import itertools
import json
import re
from fractions import Fraction as F
from pathlib import Path

BASE = "2f01bd722aaf7ab742f0b44045b947e9a29118bb"
PINS = {
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSFullAlgebraDataProbe.lean": "de8242615e4b2959e2dfa57cf0c6fdf43896acb7",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSG1APairedThetaProbe.lean": "152204ef15a6569534e0503824a697cb9ae8e4ce",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18GFermionRotation.lean": "56b0983a51366ca7029a00b237d1ef96b06500d4",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3M4LB1SOriginalSource48SkewMatrixFockBivector.lean": "d7d460fc8d2806234816e8bd2088f9cebb6addd4",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2BFSSSource48NormalizedFockGammaProbe.lean": "7abc03723b3111e4a03389b722054e50d6a9bf30",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2ColorCrossProbe.lean": "209b3808222730ca5e817d83ed32253a67513f7f",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean": "b9b8192055c70f0d001d7982669b9823c55562ed",
    "lean/OAI/MathematicalPhysics/BFSS/Core.lean": "9882359ced78b0a3bd7e2f057974bd0a031b3e60",
    "lean/OAI/MathematicalPhysics/BFSS/SpinPlaneCovariance.lean": "c262821f5532953048c9b2f3ecfbc04fa3b73f43",
    "research/zero-modes-20261223/lean/RotationAlgebra.lean": "b32780a586cdd3ed0ca2117ddeaf4697d06effc7",
    "research/zero-modes-20261223/lean/CoreRotation.lean": "eafa8e076c344ab75db6484bbfac7bdd682f0843",
    "research/zero-modes-20261223/lean/ZeroModeInvariance.lean": "868566680eb8e2bc2b3121bd3d2860ac812a61c0",
    "research/zero-modes-20261223/check_bmn_spin.py": "d2ff58739227a62dc6bc12b7f3e3d509e9bd65da",
    "research/zero-modes-20261223/check_bmn_separated.py": "f28742e4e8cc339512ce1e0b0e39c505fef7e3c9"
}
axes = range(9)
spin = range(16)
colors = range(3)
planes = [(0,1), (3,4), (5,6), (7,8)]
weights = [2]*3 + [-1]*6

def check(ok, reason):
    if not ok:
        raise ValueError(reason)

def sources(root):
    for p, digest in PINS.items():
        data = (root / p).read_bytes()
        actual = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
        check(actual == digest, "changed source " + p)
    return (root / next(p for p in PINS if p.endswith("SU2RealGammaProbe.lean"))).read_text()

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def transpose(m):
    return [list(r) for r in zip(*m)]

def mul(a,b):
    bt = transpose(b)
    return [[dot(r,c) for c in bt] for r in a]

def mv(a,x):
    return [dot(r,x) for r in a]

def scale(k,a):
    return [[k*x for x in r] for r in a]

def add(a,b):
    return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def trace(m):
    return sum(r[i] for i,r in enumerate(m))

def axes_from_words(src):
    # Independent of the parser and arithmetic in the earlier two scripts.
    letters = dict(I=eye(2), J=[[0,1],[-1,0]], X=[[0,1],[1,0]], Z=[[1,0],[0,-1]])
    gamma = []
    for word in "JIIJ JIJX JXJZ JZJZ JJIZ JJXX JJZX XIII ZIII".split():
        a = [[1]]
        for letter in word:
            a = [[x*y for x in r for y in s] for r in a for s in letters[letter]]
        gamma.append(a)
    for name, fn in [('perm',lambda r:next(i for i,v in enumerate(r) if v)),
                     ('sign',lambda r:sum(r))]:
        body = src.split('private def '+name+' :',1)[1].split('private def',1)[0]
        rows = re.findall(r'\|\s*(\d+)\s*=>\s*!\[([^\]]+)\]',body)
        check(len(rows)==9, name)
        for j,(idx,row) in enumerate(rows):
            check(int(idx)==j and [fn(r) for r in gamma[j]] ==
                  [int(v) for v in row.split(',') if v.strip()], name+idx)
    return gamma

def pfaffian(a):
    # Skew elimination in the ordered literal Majorana basis.
    a = [list(map(F,r)) for r in a]
    ans = F(1)
    while a:
        j = next((j for j,v in enumerate(a[0]) if v),None)
        if j is None:
            return F(0)
        if j != 1:
            a[j],a[1] = a[1],a[j]
            for r in a:
                r[1],r[j] = r[j],r[1]
            ans = -ans
        pivot = a[0][1]
        ans *= pivot
        ix = range(2,len(a))
        a = [[a[i][j]-(a[0][i]*a[1][j]-a[0][j]*a[1][i])/pivot
              for j in ix] for i in ix]
    return ans

def eps(i,j,k):
    if len({i,j,k})<3:
        return 0
    return 1 if (j-i)%3==1 else -1

def label(a,c):
    return 2*(3*(a//2)+c)+a%2

def spectrum(m, roots, multiplicities):
    # For real symmetric m the polynomial and Vandermonde moments suffice.
    check(m==transpose(m), "symmetric")
    n = len(m)
    t = eye(n)
    for k in range(len(roots)):
        check(trace(t)==sum(count*r**k for count,r in zip(multiplicities,roots)), "moment")
        t = mul(m,t)
    t = eye(n)
    for r in roots:
        t = mul(add(m,scale(-r,eye(n))),t)
    check(t==scale(0,eye(n)), "annihilator")

def vacuum(g, mass, nonzero, wrong=False):
    # Differentiate the literal polynomial multiplier at X=0 or sqrt(2) I.
    # Each oriented i<j derivative contributes to the charge via the ROW gamma_ij.
    # Scalar squares use the same differentiated bracket plus the cyclic mass.
    pair = {(i,j):mul(g[i],g[j]) for i,j in itertools.combinations(axes,2)}
    deriv = {}
    scalar = []
    for i,j in pair:
        for c in colors:
            row = []
            massrow = []
            for k,a in itertools.product(axes,colors):
                b = 0
                if nonzero and k==i and j<3:
                    b += 2*eps(c,a,j)
                if nonzero and k==j and i<3:
                    b += 2*eps(c,i,a)
                row.append(b)
                massrow.append(b-(2*eps(i,j,k) if j<3 and k<3 and a==c else 0))
            deriv[i,j,c] = row
            scalar.append(massrow)
    scalar += eye(27)[9:]
    hess = mul(transpose(scalar),scalar)
    if nonzero:
        spectrum(hess,[0,4,9,16],[3,1,18,5])
    else:
        spectrum(hess,[1,4],[18,9])
    # M contains the sum over the 16 basis charges before division by 16.
    M = scale(0,eye(48))
    for k,a in itertools.product(axes,colors):
        for c in colors:
            # Rows are input charge labels and columns are theta labels.
            P = mass[k] if a==c else scale(0,eye(16))
            for i,j in pair:
                coeff = deriv[i,j,c][3*k+a]
                if coeff:
                    P = add(P,scale((-1 if wrong else 1)*coeff,pair[i,j]))
            block = mul(transpose(g[k]),P)
            for alpha,beta in itertools.product(spin,spin):
                M[label(alpha,a)][label(beta,c)] += block[alpha][beta]
    check(trace(M)==0,"scalar reordering term")
    B2 = add(transpose(M),scale(-1,M))
    check(all(v%8==0 for row in B2 for v in row),"integral 2B")
    B2 = [[v//8 for v in row] for row in B2]
    squared = scale(-1,mul(B2,B2))
    pf = pfaffian(B2)
    if wrong:
        return [trace(squared), trace(mul(squared,squared)), int(pf)]
    if nonzero:
        spectrum(squared,[25,49],[16,32])
        check(pf==5**8*7**16,"nonzero well grading")
    else:
        spectrum(squared,[9],[48])
        check(pf==3**24,"zero well grading")
    return dict(pfaffian_2B=int(pf),trace_minus_4B_squared=trace(squared),
                trace_scalar_hessian=trace(hess))

def audit(root):
    g = axes_from_words(sources(root))
    T = mul(mul(g[0],g[1]),g[2])
    # Row convention for the coefficient of theta in the mass multiplier.
    M = [scale(s,transpose(mul(a,T))) for a,s in zip(g,weights)]
    u = [1,0,0,0,1,0,0,0,0,0,-1,0,0,0,-1,0]
    vectors = [u,mv(g[0],mv(g[2],u)),mv(g[0],mv(g[3],u))]
    check(all(mv(mul(g[i],g[j]),u)==mv(mul(g[0],g[1]),u) for i,j in planes),"torus")
    found = []
    for w,row in zip(vectors,[[2,-1,-1,-1],[-2,-1,-1,-1],[2,-1,1,1]]):
        check(dot(w,w)==4,"normalization")
        kinetic = [mv(transpose(a),w) for a in g]
        mass = [mv(transpose(a),w) for a in M]
        R4 = mul(kinetic,transpose(mass))
        target = scale(0,eye(9))
        for (i,j),v in zip(planes,row):
            target[i][j],target[j][i] = 4*v,-4*v
        check(R4==target,"all entries of R")
        # Differential spin term: 4 skew(A L^t) = -3 |w|² T - sum R4_ij g_i g_j.
        C = mul(transpose(kinetic),mass)
        Z = scale(-12,T)
        for i,j in planes:
            Z = add(Z,scale(-R4[i][j],mul(g[i],g[j])))
        check(scale(2,add(C,scale(-1,transpose(C))))==Z,"spin relative to orbital")
        found.append(sum(row))
    check(found==[-1,-5,3],"charge shifts")
    check([found[k]-found[0] for k in (1,2)]==[-4,4],"opposite signs")
    check(sum([2,-1,1,-1])-found[0]!=4,"one sign error")
    check(sum([2,-1,-1])-sum([-2,-1,-1])==4 and
          sum([2,-1,1])-sum([2,-1,-1])!=4,"forget one plane")
    # Check the mutation that gives the massless bracket the opposite sign.
    z = vacuum(g,M,False)
    o = vacuum(g,M,True)
    bad = vacuum(g,M,True,wrong=True)
    check(bad[0]==o['trace_minus_4B_squared'],"second moment blind control")
    check(bad[1]!=16*25**2+32*49**2,"reversed bracket fourth moment")
    check(F(22,7)**2/8 < F(5,4) < 2,"trial margin conditional on pi<22/7")
    return dict(baseline=BASE, source_pin_count=len(PINS), spinor_numerators=vectors,
                denominator=2, coefficient_sums=found, zero=z, nonzero=o,
                wrong_bracket_traces_2_4_pf=bad, correct_fourth_trace=16*25**2+32*49**2,
                scope='integer matrix and rational checks only. No graph or spectral claim.')

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root",type=Path)
    result = json.dumps(audit(parser.parse_args().root),indent=2,sort_keys=True)
    print(result)
