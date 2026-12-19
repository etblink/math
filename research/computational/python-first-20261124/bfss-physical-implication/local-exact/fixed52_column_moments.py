"""Compare nine independent columns with the pinned determinant MGF, exactly."""
import hashlib
import json
import sys
import zipfile
from fractions import Fraction
from math import comb, prod
from pathlib import Path
from functools import cache

CAP = 11
PIN = "33ad0c17c119cc5ff61d15b29ff503a47da35541"


def indices(n, length=6):
    if length == 1:
        yield (n,)
        return
    for j in range(n+1):
        for tail in indices(n-j, length-1):
            yield (j, *tail)


def degrees(p):
    a, b, c, d, e, f = p
    return 2*a+d+e, 2*b+d+f, 2*c+e+f


def one_column(p):
    # Entries of sqrt(2) times the Gaussian have variance one.
    # For degree n in Gram entries this computes 2^n times the target.
    ex = degrees(p)
    if any(k % 2 for k in ex):
        return 0
    return prod(prod(range(1, k, 2)) for k in ex)


@cache
def splits(p):
    # Only even coordinate degrees can survive in either independent group.
    out = []
    for n in range(sum(p)+1):
        for q, value in nonzero[n]:
            if all(x <= y for x, y in zip(q, p)):
                rem = tuple(y-x for x, y in zip(q, p))
                out.append((rem, value * prod(comb(y, x) for x, y in zip(q, p))))
    return out


all_p = [list(indices(n)) for n in range(CAP+1)]
nonzero = [[(p, one_column(p)) for p in row if one_column(p)] for row in all_p]
columns = dict(kv for row in nonzero for kv in row)
for count in range(2, 10):
    columns = {p: sum(w*columns[rem] for rem, w in splits(p)) for p in columns}

# The archive is only opened after the independent table is complete.
with zipfile.ZipFile(sys.argv[1]) as z:
    source = z.read("replay/audit_mgf_integral.py")
blob = hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()
if blob != PIN:
    raise ValueError("Unexpected MGF source")
scope = {"__file__": __file__, "print": lambda *args, **kwargs: None}
exec(source.split(b"\nG=T\n")[0], scope)
if scope["cap"] != CAP:
    raise ValueError("Degree changed")
rows = []
for n, row in enumerate(all_p):
    nz = 0
    for p in row:
        value = Fraction(columns.get(p, 0), 2**n)
        ex = tuple(k//2 for k in degrees(p)) if value else None
        actual = scope["gram_moment"](p)
        if actual != (ex, value):
            raise ValueError((p, actual, ex, value))
        nz += bool(value)
    rows.append(dict(degree=n, checked=len(row), nonzero=nz))
print(json.dumps(dict(source_blob=blob, columns=9, checked=sum(map(len, all_p)),
                      nonzero=len(columns), discrepancies=0, by_degree=rows), indent=2))
