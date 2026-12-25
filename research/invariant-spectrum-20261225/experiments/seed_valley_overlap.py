"""Exact test (integers and Gaussian integers): does the invariant fermion vector s (the seed) have a component on the
lowest state of the heavy fermions at the rank-one point e_(8,0)?   Label C. Not a proof about the Hamiltonian.

Modes: j = 0..7 (pairs of spinor labels), colour 0,1,2, bit = colour + 3 j. gamma^8 is +1 on j < 4 and -1 on j >= 4.
At e_(8,0) the heavy fermions have colours 1, 2 and the fermion mass term is a sum over j of commuting operators
h_j = sgn_j * i (c1* c2 - c2* c1), up to normalisation. Eigenvalues of h_j are -1, 0, 0, 1; the lowest state has one particle in every pair j.
"""
import re, itertools, sys
from collections import Counter
src = open('/home/claude/repos/math/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52SeedData.lean').read()
blocks = re.findall(r'"([0-9a-f]*)"', src[src.index('#['):])
seed = {}
for b, t in enumerate(blocks):
    for k in range(0, len(t), 6):
        seed[b * 65536 + int(t[k:k+4], 16)] = int(t[k+4:k+6], 16) - 128
N2 = sum(v * v for v in seed.values())
print('blocks', len(blocks), 'support', len(seed), 'norm^2', N2, 'coefficient at 1250881:', seed[1250881])
sgn = [1] * 4 + [-1] * 4
def overlaps(sigma):
    out = {}
    for l in range(256):
        base = sum(((l >> j) & 1) << (3 * j) for j in range(8))
        re_, im_ = 0, 0
        for t in range(256):
            m = base + sum(1 << (3 * j + 1 + ((t >> j) & 1)) for j in range(8))
            c = seed.get(m, 0)
            if c:
                # conj(prod (i sigma sgn_j)^{t_j})
                p = 0
                for j in range(8):
                    if (t >> j) & 1: p += 3 if sigma * sgn[j] == 1 else 1
                p %= 4
                if p == 0: re_ += c
                elif p == 1: im_ += c
                elif p == 2: re_ -= c
                else: im_ -= c
        if re_ or im_: out[l] = (re_, im_)
    return out
for sigma in (1, -1):
    o = overlaps(sigma)
    n = sum(a * a + b * b for a, b in o.values())
    print('sigma', sigma, ': light occupations with nonzero overlap', len(o), '; sum |.|^2 =', n, '; weight ||P s||^2/||s||^2 =', n, '/', 256 * N2, '=', n / 256 / N2)
    print('   by number of light particles:', dict(Counter(bin(l).count('1') for l in o)), ' values', Counter(o.values()).most_common(6), ' first', sorted(o.items())[:4])
