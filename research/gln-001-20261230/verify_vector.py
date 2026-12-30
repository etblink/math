"""Standalone check. Inputs: integer_vector.json and two original Lean sources."""
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
root = Path("lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler")


def source(name, oid):
    data = (root/name).read_bytes()
    assert hashlib.sha1(b"blob %d\0" % len(data)+data).hexdigest() == oid
    return data.decode()


gamma = source("BFSSMSYPythonGammaRows.lean", "818ff344566c2f2552a30591d92fb7f718efe866")
seed = source("BFSSFixed52SeedData.lean", "ea83d318f36e1a2f169169dffc7b5a6efcebda46")
data = Path(__file__).with_name("integer_vector.json").read_bytes()
assert hashlib.sha256(data).hexdigest() == "11b136dbff1e84398a466a85ebc5f0576a833425dceeed95c0e537e17d37c489"
pairs = json.loads(data)
v = dict(pairs)
assert len(v) == len(pairs) == 5150
assert all(type(j) is int and 0 <= j < 2**24 and type(t) is int and t for j,t in pairs)

blocks = re.findall(r'"([a-f0-9]*)"',seed.split("def seedBlocks")[1])
assert len(blocks) == 256
norm = dot = count = 0
for i,block in enumerate(blocks):
    assert len(block)%6 == 0
    previous = -1
    for j in range(0,len(block),6):
        suffix = int(block[j:j+4],16)
        c = int(block[j+4:j+6],16)-128
        assert previous < suffix and c
        previous = suffix
        count += 1
        norm += c*c
        dot += c*v.get(i*65536+suffix,0)
assert (count,norm,dot) == (19136,8072064,5852160)
norm_v = sum(t*t for t in v.values())
assert norm_v == 351129600


def table(name):
    rows = re.findall(r'=>\s*!\[([^\]]+)\]',gamma.split("private def "+name)[1])[:9]
    out = [list(map(int,re.findall(r'-?\d+',r))) for r in rows]
    assert len(out)==9 and all(len(r)==16 for r in out)
    return out


perm,sign = table("sourcePerm"),table("sourceSign")
for axis,colour in [(8,0),(7,1),(0,2)]:
    out = {}
    for s,t in enumerate(perm[axis]):
        left = 3*(s//2)+(colour+1)%3
        right = 3*(t//2)+(colour+2)%3
        # Fold the sign from the first bit flip into a constant.
        cut = left+s%2
        parity_mask = ((1<<cut)-1)^((1<<(right+t%2))-1)
        e = 1+s%2+t%2
        factor = sign[axis][s]*(-1)**(e//2+int(right<cut))
        for j,c in v.items():
            key = (j^(1<<left)^(1<<right), e%2)
            out[key] = out.get(key,0)+c*factor*(-1)**((j&parity_mask).bit_count()%2)
    assert all(t == 0 for t in out.values())
bound = Fraction(dot*dot,norm*norm_v)
assert bound == Fraction(254,21021)
print("PASS: 3 zero residuals, squared overlap",bound)
