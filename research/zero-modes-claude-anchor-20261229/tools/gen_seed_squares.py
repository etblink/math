#!/usr/bin/env python3
"""Write lean/SeedSquares.lean. The generator only supplies the running totals; Lean's kernel recomputes
each of them from the stored seed. Usage: gen_seed_squares.py REPO_ROOT OUT.lean"""
import re, sys
from pathlib import Path
root = Path(sys.argv[1])
text = (root / 'lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52SeedData.lean').read_text()
blocks = re.findall(r'"([0-9a-f]*)"', text.split('def seedBlocks')[1]); assert len(blocks) == 256
seed = {(b << 16) + int(w[j:j+4], 16): int(w[j+4:j+6], 16) - 128 for b, w in enumerate(blocks) for j in range(0, len(w), 6)}
out = {}
for m, c in seed.items():
    for j in range(8):
        a, b = 3*j+1, 3*j+2; d = (m >> b & 1) - (m >> a & 1)
        if d: n = m ^ 1 << a ^ 1 << b; out[n] = out.get(n, 0) + (2 if j < 4 else -2) * d * c
def per(f):
    v = [0] * 256
    for m, c in f.items(): v[m >> 16] += c * c
    return v
def chain(name, F, v, n):
    s, tot = '', 0
    for k in range(256 // n):
        part = sum(v[n*k:n*k+n]); prev = f'{name}{k-1}' if k else '(Finset.sum_range_zero _)'
        s += (f'theorem {name}{k} : ∑ b ∈ Finset.range {n*k+n}, {F} b = {tot+part} :=\n'
              f'  step{n} {n*k} {tot} {part} {prev} (by decide +kernel)\n')
        tot += part
    return s, tot
A, ta = chain('n', 'normT', per(seed), 16); B, tb = chain('s', 'swapT', per(out), 4)
assert (ta, tb) == (8072064, 430510080)
Path(sys.argv[2]).write_text((Path(__file__).parent / 'SeedSquares.template').read_text().replace('@@NORM@@', A).replace('@@SWAP@@', B))
