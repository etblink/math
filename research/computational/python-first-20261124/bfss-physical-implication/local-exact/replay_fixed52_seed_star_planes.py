#!/usr/bin/env python3
"""Exact sparse integer replay of four times the eight original plane generators.
Run from repository root. This is computational evidence, not a Lean proof.
"""
from pathlib import Path
import re
import hashlib

BASE = Path("lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler")
def read_pinned(name, sha):
    raw = (BASE / name).read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == sha
    return raw.decode()

s = read_pinned("BFSSFixed52SeedData.lean", "ea83d318f36e1a2f169169dffc7b5a6efcebda46")
g = read_pinned("SU2RealGammaProbe.lean", "b9b8192055c70f0d001d7982669b9823c55562ed")
blocks = re.findall(r'"([0-9a-f]*)"', s)
assert len(blocks) == 256
seed = {}
for b, block in enumerate(blocks):
    assert len(block) % 6 == 0
    for n in range(0, len(block), 6):
        m = b * 65536 + int(block[n:n+4], 16)
        v = int(block[n+4:n+6], 16) - 128
        assert m not in seed and v
        seed[m] = v
assert len(seed) == 19136
assert sum(v*v for v in seed.values()) == 8072064
assert seed[41600] == 21

def table(s):
    rows = re.findall(r"\| (\d) => !\[([^\]]+)\]", s)
    assert [int(i) for i, _ in rows] == list(range(9))
    return [list(map(int, re.findall(r"-?\d+", row))) for _, row in rows]

perm = table(g[g.index("private def perm"):g.index("private def sign")])
sign = table(g[g.index("private def sign"):g.index("private def gammaInt")])
assert perm[8] == list(range(16))
assert sign[8] == [1]*8 + [-1]*8

def bit(s, c):
    return 3*(s//2)+c

def weight(s, c, m):
    return (-1)**((m & ((1 << (bit(s,c) + s%2))-1)).bit_count())

def replay(seed, i):
    out = {}
    count = 0
    for p, q in enumerate(perm[i]):
        if p >= q:
            continue
        z = sign[i][p]*sign[8][q]
        assert perm[i][q] == p and sign[i][q]*sign[8][p] == -z
        for c in range(3):
            for m, v in seed.items():
                mid = m ^ (1 << bit(q,c))
                dst = mid ^ (1 << bit(p,c))
                phase = p%2 + q%2
                a = z*v*weight(q,c,m)*weight(p,c,mid)*(-1 if phase == 2 else 1)
                k = (dst, phase%2)
                out[k] = out.get(k,0) + a
                count += 1
    return count, out

for i in range(8):
    count, out = replay(seed, i)
    assert count == 459264 and len(out) == 94488
    assert not any(out.values())
    print(i, count, len(out), "zero residual")
