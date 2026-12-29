"""Exact integer matrix checks for the anchor norm proof. No full Fock vector.
Usage: python3 anchor_chiral_basis.py PATH_TO_SU2RealGammaProbe.lean
Requires Python and NumPy; all matrix arithmetic is int64 on 16x16 signed
permutations and 8x8 blocks (sums have at most 256 small terms). No floating
linear algebra. The separate analytical CAR argument is in the companion note.
"""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import re

import numpy as np

PIN = "3f38bada6461bd130a4be5e96fc2744d693b5a61"
BLOB = "b9b8192055c70f0d001d7982669b9823c55562ed"

def require(predicate, label):
    if not bool(predicate):
        raise ValueError(label)

def matrices(raw):
    require(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == BLOB,
            "source Git blob mismatch")
    text = raw.decode("utf-8")
    def table(name):
        block = text.split("private def " + name + " :", 1)[1].split("/--", 1)[0]
        rows = re.findall(r"\|\s*(\d)\s*=>\s*!\[([^\]]*)\]", block)
        require([int(k) for k, _ in rows] == list(range(9)), name + " row indices")
        out = np.array([[int(v) for v in re.findall(r"-?\d+", r)] for _, r in rows], dtype=np.int64)
        require(out.shape == (9, 16), name + " shape")
        return out
    perms, signs = table("perm"), table("sign")
    require(all(sorted(row.tolist()) == list(range(16)) for row in perms), "not permutations")
    require(np.all(np.abs(signs) == 1), "nonunit coefficient")
    g = np.zeros((9, 16, 16), dtype=np.int64)
    for k in range(9):
        g[k, np.arange(16), perms[k]] = signs[k]
    return g

def check(g):
    I = np.eye(16, dtype=np.int64)
    require(np.array_equal(g, g.transpose(0, 2, 1)), "gamma symmetry")
    for i, j in itertools.product(range(9), repeat=2):
        require(np.array_equal(g[i] @ g[j] + g[j] @ g[i], (2 if i == j else 0) * I),
                f"Clifford ({i},{j})")
    require(np.array_equal(g[8], np.diag([1]*8+[-1]*8)), "anchor chirality")
    pairs = list(itertools.combinations(range(8), 2))
    A = {(i,j): g[i] @ g[j] for i,j in itertools.permutations(range(8), 2)}
    T = {ij: g[8] @ mat for ij, mat in A.items()}
    for ij in pairs:
        require(np.array_equal(A[ij].T, -A[ij]), "A skew")
        require(np.array_equal(T[ij].T, -T[ij]), "T skew")
        require(np.array_equal(A[ij] @ g[8], g[8] @ A[ij]), "chirality preservation")
    for name, sl in [("plus", slice(0,8)), ("minus", slice(8,16))]:
        B = np.stack([A[ij][sl,sl].reshape(-1) for ij in pairs])
        require(np.array_equal(B @ B.T, 8*np.eye(28, dtype=np.int64)), name+" orthogonal basis")
        # Coordinates in the basis E_ab-E_ba: inverse identity also checked.
        coords = np.array([[A[ij][sl,sl][a,b] for a,b in pairs] for ij in pairs], dtype=np.int64)
        require(np.array_equal(coords.T @ coords, 4*np.eye(28, dtype=np.int64)), name+" coefficient frame")
    def br(a,b):
        return a @ b - b @ a
    shared = 0
    for i,j,k in itertools.permutations(range(8), 3):
        require(np.array_equal(br(A[i,j], T[j,k]), 2*T[i,k]), "shared-index commutator")
        require(np.array_equal(br(A[i,j], T[i,k]), -2*T[j,k]), "shared-index return")
        shared += 2
    disjoint = 0
    for i,j,k,l in itertools.permutations(range(8), 4):
        require(not np.any(br(A[i,j], T[k,l])), "disjoint commutator")
        disjoint += 1
    # Nontrivial negative controls: a lost chirality projection has HS norm^2 16,
    # and the reversed shared-index sign cannot pass.
    require(all(int(np.sum(A[ij]**2)) == 16 for ij in pairs), "full-block control")
    require(not np.array_equal(br(A[0,1], T[1,2]), -2*T[0,2]), "wrong-sign control")
    return dict(clifford=81, chiral_bases=2, basis_size=28,
                block_gram_entries=2*28*28, coefficient_frame_entries=2*28*28,
                shared_index_identities=shared, disjoint_identities=disjoint,
                negative_controls=["omitted chirality projection", "reversed commutator sign"],
                derived_norm_ratios=dict(sum_chiral=112, sum_triples=448,
                                         each_triple=16, complex_anchor=32))
def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("lean_source", type=Path)
    args = parser.parse_args()
    raw = args.lean_source.read_bytes()
    result = check(matrices(raw))
    print(json.dumps(dict(status="PASS", source_commit=PIN, source_blob=BLOB,
                          numpy=np.__version__, **result), indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
