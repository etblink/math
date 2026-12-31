#!/usr/bin/env python3
"""Exact finite full-turn audit; no Lean, NumPy, or large Fock arrays."""
import argparse
import hashlib
import json
from pathlib import Path
import re

BASE = "fe996ad88e5c39d17ed6633e31cc7bf88c900e7d"
BLOBS = {
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean": "b9b8192055c70f0d001d7982669b9823c55562ed",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18GFermionRotation.lean": "56b0983a51366ca7029a00b237d1ef96b06500d4",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3M4LB1SOriginalSource48SkewMatrixFockBivector.lean": "d7d460fc8d2806234816e8bd2088f9cebb6addd4",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2BFSSSource48NormalizedFockGammaProbe.lean": "7abc03723b3111e4a03389b722054e50d6a9bf30",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2FermionF2Probe.lean": "93d7ae00d4ee21ce59ab137c349590e2c496ff38",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2FermionFockProbe.lean": "dbe9241436c7d3633547e559bccd5fe1fd82de9a",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSG1APairedThetaProbe.lean": "152204ef15a6569534e0503824a697cb9ae8e4ce",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/OperatorDependencies/SU2BFSSFullAlgebraDataProbe.lean": "de8242615e4b2959e2dfa57cf0c6fdf43896acb7",
    "lean/OAI/MathematicalPhysics/BFSS/SpinPlaneCovariance.lean": "c262821f5532953048c9b2f3ecfbc04fa3b73f43",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD32PairedRotationL2Action.lean": "b356bea7e41771f7747971516d0002fe0f4478f8",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD11PairedSmoothCoreAction.lean": "4f3bc1ebcca06e22078fb0ac5de88b067cb247e5",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD20PairedPlaneL2Action.lean": "7aa77db98a60cf7d4b4d752a840f9a6c9b380112",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD33PairedRotationHaarProjection.lean": "b0038aaaebd99a6217b90d665b4d605fcde74bea",
    "research/zero-modes-20261223/lean/ZeroModeInvariance.lean": "868566680eb8e2bc2b3121bd3d2860ac812a61c0",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD7RealPlaneRotations.lean": "711828286070d2991c5b3decdbb4598b32788c73",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD8OrbitalPlaneIsometry.lean": "70d1ebf828977d687122c2b854188480eb09ced0",
    "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD9OrbitalSmoothCorePullback.lean": "2d1dc571c8fcdb5123a0291be4c2c4a5a817edb1",
    "lean/OAI/MathematicalPhysics/BFSS/Core.lean": "9882359ced78b0a3bd7e2f057974bd0a031b3e60"
}

def require(ok, message):
    if not ok:
        raise AssertionError(message)

def read_sources(root):
    data = {}
    for path, expected in BLOBS.items():
        raw = (root / path).read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(actual == expected, f"source mismatch: {path} {actual}")
        data[Path(path).name] = raw.decode()
    return data

def table(src, name, end):
    block = src.split("private def " + name + " :", 1)[1].split(end, 1)[0]
    rows = re.findall(r"\|\s*(\d+)\s*=>\s*!\[(.*?)\]", block, re.S)
    require([int(i) for i, _ in rows] == list(range(9)), name + " row indices")
    vals = [[int(t) for t in re.findall(r"-?\d+", v)] for _, v in rows]
    require(all(len(v) == 16 for v in vals), name + " row length")
    return vals

def label(a, c):
    return 2 * (3 * (a // 2) + c) + a % 2

# Canonical ascending Clifford word represented by (sign, subset mask).
def mul(x, y):
    sx, a = x
    sy, b = y
    swaps = sum((b & ((1 << p) - 1)).bit_count()
                for p in range(48) if a >> p & 1)
    return sx * sy * (-1)**swaps, a ^ b

def product(words):
    ans = (1, 0)
    for w in words:
        ans = mul(ans, w)
    return ans

def fock_action(mask, word):
    # Gamma_even = c†+c, Gamma_odd = i(c†-c).
    # Track the exact phase as an exponent of i, never floating point.
    phase = 0
    for p in reversed(range(48)):
        if word >> p & 1:
            m, r = divmod(p, 2)
            phase += 2 * (mask & ((1 << m) - 1)).bit_count()
            if r:
                phase += 1 if not (mask >> m & 1) else 3
            mask ^= 1 << m
    return mask, phase % 4

def audit(root):
    data = read_sources(root)
    src = data["SU2RealGammaProbe.lean"]
    perm = table(src, "perm", "private def sign")
    sign = table(src, "sign", "private def gammaInt")
    require(all(sorted(row) == list(range(16)) for row in perm), "permutation")
    require(all(v in (-1, 1) for row in sign for v in row), "sign")
    require(sorted(label(a,c) for a in range(16) for c in range(3)) ==
            list(range(48)), "paired labels")
    full = (1 << 48) - 1
    rows = []
    for i in range(8):
        # twice the spin-generator matrix: gamma_i gamma_8
        M = [[0]*48 for _ in range(48)]
        for a in range(16):
            b = perm[8][perm[i][a]]
            v = sign[i][a] * sign[8][perm[i][a]]
            for c in range(3):
                M[label(a,c)][label(b,c)] = v
        require(all(M[p][p] == 0 and sum(abs(v) for v in M[p]) == 1
                    for p in range(48)), "matching")
        require(all(M[p][q] == -M[q][p] for p in range(48)
                    for q in range(48)), "skew")
        pairs = [(p,q,M[p][q]) for p in range(48) for q in range(p+1,48)
                 if M[p][q]]
        require(len(pairs)==24, "24 blocks")
        require(len({p for a,b,_ in pairs for p in (a,b)})==48, "disjoint")
        # K = 1/4 sum over p<q of M[p][q] Gamma_p Gamma_q.
        # At 2pi each block exponential is M[p][q] Gamma_p Gamma_q.
        words = [(v, (1<<p)|(1<<q)) for p,q,v in pairs]
        require(all(mul(w,w) == (-1,0) for w in words), "square")
        require(all(mul(a,b) == mul(b,a) for a in words for b in words),
                "commuting blocks")
        ans = product(words)
        require(ans == (1,full), f"plane {i} full-turn sign")
        require(product([(-words[0][0],words[0][1])]+words[1:]) == (-1,full),
                "single block sign control")
        require(product(words[:-1]) != ans, "missing block control")
        require(product([mul(w,w) for w in words]) == (1,0),
                "double angle control")
        require(product([(-s,m) for s,m in words]) == ans,
                "global sign reversal is deliberately blind")
        if i == 7:
            require(pairs == [(p,p+24,-1) for p in range(24)], "axis 7 blocks")
        rows.append({"plane":i,"blocks":pairs,"full_turn_clifford_sign":ans[0],
                     "full_turn_mask_hex":hex(ans[1])})
    masks = [0, (1<<24)-1, 0xAAAAAA, 0x555555] + [1<<m for m in range(24)] + [
        (1<<m)|(1<<n) for m in range(24) for n in range(m+1,24)]
    for mask in masks:
        require(fock_action(mask, full) == (mask, 2*(mask.bit_count()%2)),
                "Fock parity action")
    # Symbolic pair action is independent of all lower-mode occupation bits:
    # both Majoranas have the identical Jordan-Wigner sign, twice, and
    # i(c†-c) contributes i on empty / -i on occupied. 24 pairs give i^24=1.
    return {"baseline":BASE,"source_blobs":BLOBS,"planes":rows,
            "fock_test_masks":len(masks),"controls":{
                "single_block_sign":"detected","omitted_block":"detected",
                "doubled_generator":"identity instead of parity",
                "all_signs_reversed":"blind (24 even)"},
            "scope":"exact finite arithmetic, not a Lean proof or index computation"}

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("root", type=Path, help="checkout at pinned baseline")
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    result = json.dumps(audit(args.root), indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")
