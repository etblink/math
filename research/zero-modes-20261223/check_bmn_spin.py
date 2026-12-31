#!/usr/bin/env python3
"""Exact checks of BMN spin identities at the paired SU(2) source baseline.

Uses integer arithmetic, the literal Lean signed-permutation tables, and
polarization tests for quadratic forms in all 16 real spinor coordinates.
The script does not check unbounded operators or prove any Lean theorem.
"""
import argparse
import hashlib
import itertools as it
import json
from pathlib import Path
import re

BASE = "5cdf3fe9bd9e48a0f374a941922d7d93c111dade"
BLOBS = {
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean": "b9b8192055c70f0d001d7982669b9823c55562ed",
    "lean/OAI/MathematicalPhysics/BFSS/Core.lean": "9882359ced78b0a3bd7e2f057974bd0a031b3e60",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSG1APairedThetaProbe.lean": "152204ef15a6569534e0503824a697cb9ae8e4ce",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSFullAlgebraDataProbe.lean": "de8242615e4b2959e2dfa57cf0c6fdf43896acb7",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2ColorCrossProbe.lean": "209b3808222730ca5e817d83ed32253a67513f7f",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18GFermionRotation.lean": "56b0983a51366ca7029a00b237d1ef96b06500d4",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3M4LB1SOriginalSource48SkewMatrixFockBivector.lean": "d7d460fc8d2806234816e8bd2088f9cebb6addd4",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2BFSSSource48NormalizedFockGammaProbe.lean": "7abc03723b3111e4a03389b722054e50d6a9bf30",
    "lean/OAI/MathematicalPhysics/BFSS/SpinPlaneCovariance.lean": "c262821f5532953048c9b2f3ecfbc04fa3b73f43"
}

def require(ok, name):
    if not ok:
        raise AssertionError(name)

def read_sources(root):
    out = {}
    for path, expected in BLOBS.items():
        data = (root / path).read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(actual == expected, "source mismatch " + path)
        out[Path(path).name] = data.decode()
    return out

n = 16
indices = range(n)
I = [[int(i == j) for j in indices] for i in indices]

def scale(a, M):
    return [[a*x for x in row] for row in M]

def add(M, N):
    return [[a+b for a,b in zip(r,s)] for r,s in zip(M,N)]

def mm(M, N):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*N)] for row in M]

def mv(M, v):
    return [sum(a*b for a,b in zip(row,v)) for row in M]

def tr(M):
    return sum(M[i][i] for i in range(len(M)))

def tp(M):
    return list(map(list, zip(*M)))

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

def vs(a, v):
    return [a*x for x in v]

def va(u,v):
    return [a+b for a,b in zip(u,v)]

def table(src, name, end):
    block = src.split("private def " + name + " :", 1)[1].split(end, 1)[0]
    rows = re.findall(r"\|\s*(\d+)\s*=>\s*!\[(.*?)\]", block, re.S)
    require([int(i) for i,_ in rows] == list(range(9)), name + " rows")
    vals = [[int(t) for t in re.findall(r"-?\d+", v)] for _,v in rows]
    require(all(len(v) == 16 for v in vals), name + " row length")
    return vals

def matching(M):
    d = len(M)
    require(all(M[p][p] == 0 and sum(abs(x) for x in M[p]) == 1
                for p in range(d)), "signed matching")
    require(all(M[p][q] == -M[q][p] for p in range(d) for q in range(d)),
            "skew matching")
    pairs = [(p,q,M[p][q]) for p in range(d) for q in range(p+1,d) if M[p][q]]
    require(len(pairs)*2 == d, "matching size")
    ordered = [p for a,b,_ in pairs for p in (a,b)]
    inversions = sum(a>b for i,a in enumerate(ordered) for b in ordered[i+1:])
    sign = (-1)**inversions
    for _,_,s in pairs:
        sign *= s
    return pairs, sign

def audit(root):
    src = read_sources(root)["SU2RealGammaProbe.lean"]
    perm = table(src,"perm","private def sign")
    sign = table(src,"sign","private def gammaInt")
    G = [[[sign[a][i] if perm[a][i] == j else 0 for j in indices]
          for i in indices] for a in range(9)]
    require(all(tp(g) == g for g in G), "symmetric Clifford axes")
    for i,j in it.product(range(9), repeat=2):
        require(add(mm(G[i],G[j]),mm(G[j],G[i])) == scale(2*int(i==j),I),"CAR")
    Q = {(i,j):mm(G[i],G[j]) for i,j in it.combinations(range(9),2)}
    T = mm(Q[0,1],G[2])
    require(tp(T)==scale(-1,T) and mm(T,T)==scale(-1,I),"T")
    require(all(mm(T,g)==scale(1 if i<3 else -1,mm(g,T))
                for i,g in enumerate(G)), "T commutation split")
    s = [2]*3 + [-1]*6
    L = [scale(s[i],mm(g,T)) for i,g in enumerate(G)]
    planes = [(0,1),(3,4),(5,6),(7,8)]
    J = [Q[p] for p in planes]
    P8 = I
    for j in J[1:]:
        require(mm(J[0],j)==mm(j,J[0]), "torus commuting")
        P8=mm(P8,add(I,scale(-1,mm(J[0],j))))
    require(tp(P8)==P8 and mm(P8,P8)==scale(8,P8) and tr(P8)==16,"rank two projector")
    # The factor eight is retained; divide only by the integer gcd to obtain
    # a simple unnormalized vector. Normalization is exact via its norm squared.
    import math
    u = next(list(col) for col in zip(*P8) if any(col))
    gcd = math.gcd(*u)
    u = [a//gcd for a in u]
    v = mv(J[0],u)
    nu = dot(u,u)
    require(nu==dot(v,v) and dot(u,v)==0 and
            scale(8,[[a*b+c*d for b,d in zip(u,v)] for a,c in zip(u,v)])==
            scale(nu,P8), "projector span")
    require(all(mv(j,u)==v and mv(j,v)==vs(-1,u) for j in J),"plane action")
    sigma = next(a//b for a,b in zip(mv(G[2],u),u) if b)
    require(sigma in (-1,1) and mv(G[2],u)==vs(sigma,u) and
            mv(G[2],v)==vs(sigma,v),"third gamma eigenvalue")

    def rotation(A,M):
        return [[dot(a,b) for b in M] for a in A]
    def data_for(w, mass_maps):
        A = [mv(g,w) for g in G]
        M = [mv(l,w) for l in mass_maps]
        return A,M,rotation(A,M)
    Au,Mu,Ru = data_for(u,L)
    expected = {p: sigma*nu*(-2 if p==planes[0] else 1) for p in planes}
    require(all(Ru[i][j] == expected.get((i,j),0)
                for i,j in it.combinations(range(9),2)),"torus R weights")
    # Check all coefficients of each homogeneous quadratic identity.
    basis=I
    tests = basis + [va(basis[i],basis[j]) for i,j in it.combinations(indices,2)]
    triples=list(it.combinations(range(9),3))
    for w in tests:
        nw=dot(w,w)
        A,M,R=data_for(w,L)
        require(all(dot(M[i],M[j])==int(i==j)*s[i]**2*nw
                    for i,j in it.product(range(9),repeat=2)),"mass Gram")
        require(all(R[i][j]==-R[j][i] and (not ((i<3)!=(j<3)) or R[i][j]==0)
                    for i,j in it.product(range(9),repeat=2)),"R skew, split")
        # C = skew(sum A_i L_i^t); test 4C = -3|w|^2 T - sum_{i<j} R_ij gamma_ij.
        lhs=[[2*sum(a[p]*b[q]-a[q]*b[p] for a,b in zip(A,M))
              for q in indices] for p in indices]
        rhs=scale(-3*nw,T)
        for (i,j),g in Q.items():
            rhs=add(rhs,scale(-R[i][j],g))
        require(lhs==rhs,"kinetic mass contraction")
        B={p:vs(-1,mv(g,w)) for p,g in Q.items()}
        for i,j,k in triples:
            c=dot(B[i,j],M[k])+dot(B[j,k],M[i])-dot(B[i,k],M[j])
            require(c==(-6*nw if (i,j,k)==(0,1,2) else 0),"cyclic bracket mass")
    require(all(sum(data_for(w,L)[2][i][j] for w in basis)==0
                for i,j in it.product(range(9),repeat=2)), "R spin average")

    # Correct spin-column conventions fix the actual linear mass operator.
    # Skew commutator verifies equivariance: [S,L_i] = vector rotation + L_i S;
    # use 2S=gamma_p gamma_q to keep integer arithmetic.
    for (p,q),g in Q.items():
        if (p<3)!=(q<3):
            continue
        for i in range(9):
            c=add(mm(g,L[i]),scale(-1,mm(L[i],g)))
            expect=scale(2,L[p]) if i==q else scale(-2,L[q]) if i==p else scale(0,I)
            require(c==expect,"mass covariance")

    # Native flattened source label p=2*(3*(alpha//2)+color)+alpha%2.
    def label(a,c):
        return 2*(3*(a//2)+c)+a%2
    T48=[[0]*48 for _ in range(48)]
    for a,b,c in it.product(indices,indices,range(3)):
        T48[label(a,c)][label(b,c)] = T[a][b]
    tpairs,pf=matching(T48)
    require(pf==1,"BMN vacuum grading agrees with source parity")

    # At the nontrivial massive vacuum x_a=(sqrt(2)m/h)e_a, define
    # C=sum_a (e_a cross) tensor (T gamma_a), in native flattening.
    def eps(a,b,c):
        if len({a,b,c})<3:
            return 0
        return 1 if (a,b,c) in [(0,1,2),(1,2,0),(2,0,1)] else -1
    # e_a cross sends e_d to sum_c epsilon(c,a,d)e_c.
    TG=[mm(T,G[a]) for a in range(3)]
    C48=[[0]*48 for _ in range(48)]
    for i,j,c,d in it.product(indices,indices,range(3),range(3)):
        C48[label(i,c)][label(j,d)]=sum(eps(c,a,d)*TG[a][i][j] for a in range(3))
    Id48=[[int(i==j) for j in range(48)] for i in range(48)]
    require(tp(C48)==C48 and tr(C48)==0,"vacuum spin-color symmetric traceless")
    require(add(mm(C48,C48),C48)==scale(2,Id48),"vacuum spin-color quadratic")
    require(mm(T48,C48)==mm(C48,T48),"vacuum polarization commutes")
    # 2B/m=T48(3I+4C48), where B is the fermionic Hamiltonian matrix.
    B2=mm(T48,add(scale(3,Id48),scale(4,C48)))
    require(tp(B2)==scale(-1,B2),"vacuum skew")
    B2sq=mm(B2,B2)
    require(B2sq==add(scale(-41,Id48),scale(-8,C48)),"vacuum frequencies squared")
    # Eigenvalues of C48 are +1 (32) and -2 (16); B frequencies
    # at mass one are 7/2 (16 pairs) and 5/2 (8 pairs).
    # The changed polarization reverses 8 pairs and hence retains even parity.
    require(tr(B2sq)==-1968,"frequency multiplicities")
    # Product i*T_pq Gamma_p Gamma_q has eigenvalue (-1)^24 in the ground
    # state. i^24=1, so native parity of that ground state is Pf(T48).
    # Negative controls: a particle-hole flip on exactly one matched block
    # reverses the sign, while a global T sign change is necessarily blind.
    flip=[row[:] for row in T48]
    p,q,_=tpairs[0]
    flip[p][q]*=-1; flip[q][p]*=-1
    require(matching(flip)[1]==-pf, "single-block grading sign control")
    require(matching(scale(-1,T48))[1]==pf,"global sign blind")
    # Reverse the mass sign: the cubic sign must become wrong.
    Mwrong=[vs(-1,m) for m in Mu]
    B={p:vs(-1,mv(g,u)) for p,g in Q.items()}
    wrong=dot(B[0,1],Mwrong[2])+dot(B[1,2],Mwrong[0])-dot(B[0,2],Mwrong[1])
    require(wrong==6*nu, "mass sign control")
    return dict(baseline=BASE,source_blobs=BLOBS,planes_zero_based=planes,
                projector_numerator=P8,projector_denominator=8,projector_rank=2,
                spinor_numerator=u,spinor_norm_sq=nu,second_spinor_numerator=v,
                gamma2_eigenvalue=sigma,R_upper_numerator={f"{i},{j}":Ru[i][j]
                for i,j in it.combinations(range(9),2)},R_denominator=nu,
                mass_weights=s,quadratic_polarization_test_count=len(tests),
                checked_cyclic_triples_per_test=len(triples),mass_matching=tpairs,
                pfaffian_T48=pf,grading_flip_control=-pf,mass_sign_control=wrong,
                nontrivial_vacuum_C_eigenvalues={"1":32,"-2":16},
                nontrivial_vacuum_fermion_frequency_pairs={"7/2":16,"5/2":8},
                nontrivial_vacuum_B2_square_trace=tr(B2sq),
                scope="exact finite identities; no Lean execution or operator-domain proof")

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("--output",type=Path)
    args=ap.parse_args()
    out=json.dumps(audit(args.root),indent=2,sort_keys=True)+"\n"
    if args.output:
        args.output.write_text(out)
    else:
        print(out,end="")
