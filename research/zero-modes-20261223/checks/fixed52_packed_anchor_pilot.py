"""Bounded exact native-coordinate anchor pilot (Python standard library only).

Run from a checkout of the pinned baseline:
    python research/zero-modes-20261223/checks/fixed52_packed_anchor_pilot.py --root .
No adapted modes, reconstructed operator matrices or archived binaries.
Frozen coefficients are read only for comparison, not for moment computation.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import re

PREFIX = "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/"
LOCAL = "research/computational/python-first-20261124/bfss-physical-implication/"
INPUTS = {
    PREFIX + "BFSSFixed52SeedData.lean": "ea83d318f36e1a2f169169dffc7b5a6efcebda46",
    LOCAL + "LITERAL_FIXED52_TRIAL_001.json": "1737fd8df46d561530ccc7b8cd3d7f3bc223148d",
    LOCAL + "local-exact/reconstruction_13fit_2hold.json": "aef623abeed41d60c3c5ce1462c26a4582364964",
}


def read_pinned(root, path, digest):
    raw = (root / path).read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == digest
    return raw.decode()


def seed(text):
    blocks = re.findall(r'"([0-9a-f]*)"', text.split("def seedBlocks")[1])
    assert len(blocks) == 256
    out = {}
    for b, word in enumerate(blocks):
        assert len(word) % 6 == 0
        last = -1
        for j in range(0, len(word), 6):
            m = int(word[j:j+4], 16)
            c = int(word[j+4:j+6], 16) - 128
            assert m > last and c
            out[(b << 16) + m] = c
            last = m
    return out


def apply(v, wrong=False):
    """Eight signed swaps, after pairing the 16 literal spin labels."""
    out = defaultdict(int)
    for m, c in v.items():
        for j in range(8):
            a = 3*j+1
            b = a+1
            d = 2*(((m >> b) & 1)-((m >> a) & 1))
            if d:
                g = 1 if j < 4 or wrong else -1
                out[m ^ (1 << a) ^ (1 << b)] += g*d*c
    return {m: c for m, c in out.items() if c}


def reference(v):
    """Unpaired literal 16-term sign rule, not using the eight-swap identity."""
    out = defaultdict(int)
    for m, c in v.items():
        for s in range(16):
            a = 3*(s//2)+1
            b = a+1
            k = s % 2
            mid = m ^ (1 << b)
            dest = mid ^ (1 << a)
            exp = (mid & ((1 << (a+k))-1)).bit_count() + (m & ((1 << (b+k))-1)).bit_count() + k
            out[dest] += (1 if s < 8 else -1)*(-1 if exp % 2 else 1)*c
    return {m: c for m, c in out.items() if c}


def inner(a, b):
    return sum(c*b.get(m, 0) for m, c in a.items())


def cube_key(m):
    for j in range(8):
        a, b = 3*j+1, 3*j+2
        if ((m >> a) & 1) != ((m >> b) & 1):
            m = (m | (1 << a)) & ~(1 << b)
    return m


def cube_size(m):
    return 1 << sum(((m >> (3*j+1)) ^ (m >> (3*j+2))) & 1 for j in range(8))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path("."))
    args = parser.parse_args()
    data = [read_pinned(args.root, p, h) for p,h in INPUTS.items()]
    v = seed(data[0])
    n = inner(v, v)
    assert len(v) == 19136 and n == 8072064 and v[41600] == 21
    r = apply(v)
    assert r[41728] == -84
    assert apply(v, True) != r  # reversed last four gamma signs
    assert inner(v, r) == 0
    groups = Counter(map(cube_key, v))
    assert set(map(cube_key, r)) <= groups.keys()
    counts = Counter(map(cube_size, groups))
    # Z=iB, Y=Z/sqrt(2); normalized ||Y^p v||²=||B^p v||²/(2^p ||v||²).
    moments, out = {}, []
    w = v
    for p in range(9):
        norm = inner(w, w)
        q = F(norm, 2**p*n)
        moments[2*p] = q
        out.append({"power": p, "support": len(w), "B_power_norm_sq": norm, "normalized_Y_even_moment": str(q)})
        if p < 8:
            fast = apply(w)
            assert fast == reference(w)
            assert inner(w, fast) == 0
            assert set(map(cube_key, fast)) <= groups.keys()
            w = fast
    rows = json.loads(data[1])["rows"]
    records = json.loads(data[2])["records"]
    sections = defaultdict(list)
    for row in rows:
        sections[f"{row['width']},{row['degree']}"].append(row)
    pure = {sec: rs for sec, rs in sections.items() if all(r["seed"] == "S" for r in rs)}
    assert len(pure) == 10

    def moment(k):
        return F(0) if k % 2 else moments[k]

    def exact(l, r, extra):
        return sum(int(a["coefficient"])*int(b["coefficient"])*moment(a["power"]+b["power"]+extra)
                   for a in pure[l] for b in pure[r] if not any(a["exponents"][1:]) and not any(b["exponents"][1:]))

    def frozen(row):
        return sum(F(c["coefficient"]) for c in row.get("coefficients", []) if not any(c["exponents"][1:]))

    checks = []
    for family, extra in (("mass", 0), ("y", 1)):
        for row in records[family]:
            l, r = row["pair"]
            if l not in pure or r not in pure:
                continue
            calculated, expected = exact(l, r, extra), frozen(row)
            assert calculated == expected, (family, l, r, calculated, expected)
            checks.append({"family": family, "pair": row["pair"], "degree": row["degree"], "value": str(calculated)})
    # Degree-one sections: by invariance the linear-coordinate Gram is scalar.
    # Tau is the trace of that Gram, hence 27 times its anchor value.
    # The code checks the predicted frozen relation; its all-x proof is analytical.
    for row in records["tau"]:
        l, r = row["pair"]
        if l.endswith(",1") and r.endswith(",1"):
            calculated = 27*exact(l, r, 0)
            assert calculated == frozen(row)
            checks.append({"family": "tau", "pair": row["pair"], "degree": 0, "value": str(calculated)})
    assert Counter(c["family"] for c in checks) == {"mass": 55, "y": 55, "tau": 3}
    # Missing factor 1/sqrt(2) and omission of the i^2 phase both change known nonzero values.
    assert F(inner(r := apply(v), r), n) != moments[2]
    assert -moments[2] != moments[2]
    print(json.dumps({
        "input_git_blobs": INPUTS,
        "seed_norm_sq": n, "seed_support": len(v), "anchor_entry": apply(v)[41728],
        "invariant_cube_count": len(groups),
        "cube_sizes": dict(sorted(counts.items())),
        "cube_union_size": sum(size*count for size,count in counts.items()),
        "literal_16_term_replays": 8, "wrong_gamma_sign_detected": True,
        "moments": out, "pure_sections": sorted(pure),
        "counts": dict(Counter(c["family"] for c in checks)),
        "checks": checks,
    }, indent=2))


if __name__ == "__main__":
    main()
