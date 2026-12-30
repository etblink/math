"""Exact finite root-grading check for HW2, not a representation proof on BFSS.
Source convention: MixedWeights.dm, TopWeight.comm, MixedWeights.HW2.
Run: python3 research/multiplets-20261227/checks/mixed_root_grading.py
Requires SymPy; no floating point or Fock construction.
"""
import hashlib
import json
from itertools import combinations, product
from pathlib import Path

import sympy as s

N = 9
I = s.I
pairs = list(combinations(range(N), 2))
planes = [(8,7), (6,5), (4,3), (2,1)]
weights = [4,3,2,1]
e = [s.eye(N)[:,k] for k in range(N)]
zero = s.zeros(N)
def dm(a,b):
    return I * (e[b]*e[a].T-e[a]*e[b].T)
def wedge(u,v):
    return I * (v*u.T-u*v.T)
def coord(A):
    return s.Matrix([A[a,b]/(-I) for a,b in pairs]).applyfunc(s.expand)
def comm(A,B):
    return (A*B-B*A).applyfunc(s.expand)
def eq(A,B):
    return (A-B).applyfunc(s.expand)==s.zeros(*A.shape)

def main():
    # Read literal source convention (pins printed in the result); the
    # matrices below are the explicit formula, not imported Lean code.
    root = Path(__file__).resolve().parents[3]
    paths = [
        "research/multiplets-claude-20261228/lean/MixedWeights.lean",
        "research/rotation-sectors-20261226/lean/TopWeight.lean",
    ]
    hashes = {}
    for path in paths:
        data = (root/path).read_bytes()
        hashes[path] = hashlib.sha256(data).hexdigest()
    expected = {
            "research/multiplets-claude-20261228/lean/MixedWeights.lean": "a00511fe630dbebab64411dcf24582d31425c56609849a334465dab60cab9fd4",
            "research/rotation-sectors-20261226/lean/TopWeight.lean": "98ad653dfea638bd89c8f491919730ef66dbe0dc9848a7c16069eae8e1bf6491"
    }
    assert hashes == expected, "source pin mismatch"
    for (a,b),(c,d) in product(pairs,repeat=2):
        rhs=-I*((dm(a,d) if b==c else zero)-(dm(b,d) if a==c else zero)
                -(dm(a,c) if b==d else zero)+(dm(b,c) if a==d else zero))
        assert eq(comm(dm(a,b),dm(c,d)),rhs)
    H = sum((k*dm(a,b) for k,(a,b) in zip(weights,planes)),zero)
    pol = []
    for k,(a,b) in zip(weights,planes):
        pol.extend([(k,e[a]+I*e[b]),(-k,e[a]-I*e[b])])
    pol.append((0,e[0]))
    assert all(eq(H*v,k*v) for k,v in pol)
    roots = [(k+l,wedge(u,v)) for (k,u),(l,v) in combinations(pol,2)]
    M = s.Matrix.hstack(*(coord(A) for _,A in roots))
    assert M.rank()==36
    assert all(eq(comm(H,A),k*A) for k,A in roots)
    plus = [A for k,A in roots if k>0]
    minus = [A for k,A in roots if k<0]
    cartan = [A for k,A in roots if k==0]
    assert list(map(len,(plus,minus,cartan)))==[16,16,4]
    C = s.Matrix.hstack(*(coord(dm(a,b)) for a,b in planes))
    assert C.row_join(s.Matrix.hstack(*(coord(A) for A in cartan))).rank()==4
    # HW2 has annihilator equations for both raising families and all
    # generators on the five transverse axes.
    first=[dm(8,k)+I*dm(7,k) for k in range(7)]
    second=[dm(6,k)+I*dm(5,k) for k in range(5)]
    trans=[dm(a,b) for a,b in combinations(range(5),2)]
    A=s.Matrix.hstack(*(coord(B) for B in first+second+trans))
    P=s.Matrix.hstack(*(coord(B) for B in plus))
    assert A.rank()==22 and A.row_join(P).rank()==22
    # Missing second raising equations cannot imply all positive-root equations.
    B=s.Matrix.hstack(*(coord(B) for B in first+trans))
    assert B.row_join(P).rank()>B.rank()
    # A reversed polarization sign cannot have the claimed positive grade.
    assert not eq(H*(e[8]-I*e[7]),4*(e[8]-I*e[7]))
    # Equal leading Cartan coefficients lose regularity.
    Hbad=H-dm(8,7)
    assert any(k!=0 and eq(comm(Hbad,A),zero) for k,A in roots)
    print(json.dumps(dict(status="EXACT_FINITE_GRADING_CHECK_ONLY",source_sha256=hashes,
        basis_rank=36,positive=16,negative=16,zero=4,
        grading_identities=36,source_commutator_checks=1296,HW2_annihilator_rank=22,
        positive_in_HW2_annihilator=True,
        controls=["missing second raising family","reversed polarization","nonregular Cartan"]),indent=2))
if __name__=="__main__":
    main()
