#!/usr/bin/env python3
"""Write lean/SecondSquares.lean. The generator only supplies running totals; Lean's kernel recomputes
each of them. Usage: gen_second_squares.py REPO_ROOT OUT.lean"""
import re, sys
from pathlib import Path
root = Path(sys.argv[1])
text = (root / 'lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52SeedData.lean').read_text()
blocks = re.findall(r'"([0-9a-f]*)"', text.split('def seedBlocks')[1]); assert len(blocks) == 256
seed = {(b << 16) + int(w[j:j+4], 16): int(w[j+4:j+6], 16) - 128 for b, w in enumerate(blocks) for j in range(0, len(w), 6)}
def swap(f):
    out = {}
    for m, c in f.items():
        for j in range(8):
            a, b = 3*j+1, 3*j+2; d = (m >> b & 1) - (m >> a & 1)
            if d: n = m ^ 1 << a ^ 1 << b; out[n] = out.get(n, 0) + (2 if j < 4 else -2) * d * c
    return {m: c for m, c in out.items() if c}
one = swap(seed); two = swap(one)
assert (sum(c*c for c in one.values()), sum(c*c for c in two.values()), len(one)) == (430510080, 47465693184, 17856)
v = [0] * 256
for m, c in two.items(): v[m >> 16] += c * c
def chain(name, F, v):
    s, tot = '', 0
    for k in range(64):
        part = sum(v[4*k:4*k+4]); prev = f'{name}{k-1}' if k else '(Finset.sum_range_zero _)'
        s += (f'theorem {name}{k} : ∑ b ∈ Finset.range {4*k+4}, {F} b = {tot+part} :=\n'
              f'  step4 {4*k} {tot} {part} {prev} (by decide +kernel)\n'); tot += part
    return s
Path(sys.argv[2]).write_text((Path(__file__).parent / 'SecondSquares.template').read_text()
    .replace('@@GAP@@', chain('z', 'gapT', [0]*256)).replace('@@TWO@@', chain('t', 'twoT', v)))
