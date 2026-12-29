"""Exact integer coefficient checks, not a Lean proof or a Fock evaluation.
Run from repository root: python3 research/multiplets-20261227/checks/mixed_hamiltonian_commutator.py
Uses the existing blob-pinned gamma parser. Source: CoreHamiltonian.freq,
MixedType.K_apply. Scale out the sqrt(2) in the frequency matrix.
"""
from itertools import combinations, product
from pathlib import Path
import json
import numpy as np
from anchor_chiral_basis import matrices, require

ROOT = Path(__file__).resolve().parents[3]
GAMMA = ROOT / "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean"
def eps(a,b,c):
    return 0 if len({a,b,c}) < 3 else (-1)**sum(u>v for u,v in ((a,b),(a,c),(b,c)))

def checks(g):
    I = np.eye(16, dtype=np.int64)
    require(np.array_equal(g, g.transpose(0,2,1)), "gamma symmetry")
    for i,j in product(range(9), repeat=2):
        require(np.array_equal(g[i]@g[j]+g[j]@g[i], 2*(i==j)*I), "Clifford")
    def evaluate(x):
        # literal source frequency / sqrt(2): -epsilon(a,b,c)
        cols = np.einsum("ia,ist->ast", x, g)
        F = np.block([[sum((-eps(a,b,c)*cols[c] for c in range(3)), np.zeros_like(I))
                       for a in range(3)] for b in range(3)])
        v = np.concatenate(list(cols), axis=0)
        fv = F@v
        # cyclic orientation fixed by source frequency sign
        comm = np.concatenate([cols[c]@cols[a]-cols[a]@cols[c]
                               for c,a in [(2,1),(0,2),(1,0)]], axis=0)
        gram = x.T@x
        V = sum(int(gram[a,a]*gram[b,b]-gram[a,b]**2) for a,b in combinations(range(3),2))
        require(np.array_equal(F.T,-F), "frequency skew")
        require(np.array_equal(fv,comm), "signed block identity")
        require(np.array_equal(fv.T@fv,4*V*I), "coefficient Gram")
        return V,fv,cols
    basis = np.eye(27,dtype=np.int64).reshape(27,9,3)
    # all diagonal and cross terms of homogeneous quadratic signed-block identity
    for e in basis:
        evaluate(e)
    for i,j in combinations(range(27),2):
        evaluate(basis[i]+basis[j])
    rng = np.random.default_rng(20261229)
    for _ in range(80):
        n = rng.integers(-3,4,size=9)
        q = rng.integers(-3,4,size=3)
        V,fv,_ = evaluate(n[:,None]*q[None,:])
        require(V==0 and not np.any(fv), "rank-one cancellation")
    for _ in range(80):
        evaluate(rng.integers(-3,4,size=(9,3)))
    x = np.zeros((9,3),dtype=np.int64)
    x[0,0]=x[1,1]=1
    V,fv,C=evaluate(x)
    require(V==1 and np.any(fv), "rank-two control nonzero")
    require(not np.array_equal(-fv,fv), "reversed sign control")
    require(not np.array_equal(fv.T@fv, 2*V*I), "wrong normalization control")
    # A plus rather than minus between the two Clifford products fails on a rank-one point.
    x[1,1]=0
    x[0,1]=1
    V,fv,C=evaluate(x)
    require(not np.any(fv) and np.any(C[1]@C[0]+C[0]@C[1]), "lost antisymmetry control")
    return dict(status="EXACT_COEFFICIENT_CHECK_ONLY", gamma_clifford=81,
                quadratic_determining_points=27+351, rank_one_points=80, random_points=80,
                controls=["reversed sign", "wrong normalization", "lost antisymmetry"],
                formula="(freq/sqrt(2) @ principal_coefficients).T @ (freq/sqrt(2) @ principal_coefficients) = 4 V I",
                inferred_car_operator_norm_squared="4 V")

if __name__ == "__main__":
    print(json.dumps(checks(matrices(GAMMA.read_bytes())), indent=2))
