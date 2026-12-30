"""Exact GLN-001 check. Python 3.10+, standard library. Run from repo root."""
import hashlib
import json
from fractions import Fraction as F
from math import comb, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
BASE = Path("research/zero-modes-20261223/triangle-moments-20261230")


def read(name, sha):
    data = (BASE / name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return json.loads(data)


cert = read("compression.json", "6682191f1a5aeff70b14c2b2acca887cf374b1581722b4cea60202c71a66c71d")
raw = read("moments.json", "9ce07f915cc5b9b897b31e8995b0814095f4ee30eebaa2cb14d83c84424587f8")
reps = cert["representatives"]
assert len(reps) == 18 and sum(r["dimension"] for r in reps) == 23266
assert sum(r["weight"] * sum(y*y for _, y in r["nonzero"]) for r in reps) == cert["seed_norm_sq"] == 8072064


def invariants(x):
    a, b, c = (t*t for t in x)
    return a+b+c, a*b+b*c+c*a, a*b*c


def H(x):
    a, b, c = x
    return ((0, 2*c, 2*b), (2*c, 0, 2*a), (2*b, 2*a, 0))


def characteristic(h):
    # det(z I - h) for a symmetric zero-diagonal 3 by 3 matrix.
    p, q, r = h[0][1], h[0][2], h[1][2]
    return (1, 0, -(p*p+q*q+r*r), -2*p*q*r)


def trace_moments(h):
    # One 8-state factor has two zero blocks, h and -h.
    power = [[int(i == j) for j in range(3)] for i in range(3)]
    one = [F(1)]
    for k in range(1, 7):
        power = [[sum(a*b for a, b in zip(row, col)) for col in zip(*h)] for row in power]
        one.append(F(sum(power[i][i] for i in range(3)), 4) if k % 2 == 0 else F(0))
    total = [F(1)] + [F(0)]*6
    for _ in range(8):
        total = [sum(comb(k, i)*one[i]*total[k-i] for i in range(k+1)) for k in range(7)]
    return total[2], total[4], total[6]


def apply(v, minus, plus, h):
    # Move one ternary digit at a time. No arrays or fixed-width sums.
    out = {}
    n = minus + plus
    for j in range(n):
        stride = 3**(n-1-j)
        sign = -1 if j < minus else 1
        for index, value in v.items():
            col = (index // stride) % 3
            for row in range(3):
                if h[row][col]:
                    target = index + (row-col)*stride
                    out[target] = out.get(target, 0) + sign*h[row][col]*value
    return {i: c for i, c in out.items() if c}


def seed_moments(h):
    totals = [0]*6
    for rep in reps:
        m, p = rep["type"]
        v = dict(rep["nonzero"])
        assert len(v) == len(rep["nonzero"]) and all(0 <= i < 3**(m+p) for i in v)
        for k in range(6):
            v = apply(v, m, p, h)
            totals[k] += rep["weight"]*sum(y*y for y in v.values())
    return [F(t, 8072064 * 2**p) for p, t in enumerate(totals, 1)]


def polynomial(d, inv):
    return sum(F(c)*prod(t**int(e) for t, e in zip(inv, key.split(",")))
               for key, c in raw["moments"][str(d)].items())


def recover(trace2, trace6, seed4):
    s = trace2 / 16
    u = (seed4 - F(48512, 33)*s*s) * F(11, 14568)
    v = (trace6 - 54016*s**3) / 1536
    return s, u, v


def original_data():
    # Read the two original Lean tables. Decode 3-byte words, big endian.
    def literal(name, expected):
        path = Path("lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler") / name
        data = path.read_bytes()
        assert hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest() == expected
        return data.decode()

    gamma = literal("BFSSMSYPythonGammaRows.lean", "818ff344566c2f2552a30591d92fb7f718efe866")
    seed = literal("BFSSFixed52SeedData.lean", "ea83d318f36e1a2f169169dffc7b5a6efcebda46")
    blocks = seed.split("def seedBlocks", 1)[1].split('"')[1::2]
    assert len(blocks) == 256
    w = {}
    for block, digits in enumerate(blocks):
        data = bytes.fromhex(digits)
        assert len(data) % 3 == 0
        for i in range(0, len(data), 3):
            mask = (block << 16) | int.from_bytes(data[i:i+2], "big")
            assert mask not in w
            w[mask] = (data[i+2]-128, 0)
    assert len(w) == 19136 and sum(r*r for r, _ in w.values()) == 8072064

    def row(name, i):
        section = gamma.split("private def " + name, 1)[1]
        terms = section.split(f"| {i} => ![", 1)[1].split("]", 1)[0]
        values = list(map(int, terms.split(",")))
        assert len(values) == 16
        return values

    terms = []
    for a, axis in enumerate((8, 7, 0)):
        for s, (t, sign) in enumerate(zip(row("sourcePerm", axis), row("sourceSign", axis))):
            u = 3*(s//2) + (a+1)%3
            v = 3*(t//2) + (a+2)%3
            terms.append((a, sign, u, s%2, v, t%2))
    assert len(terms) == 48
    return w, terms


def direct(x):
    # K on packed occupations. Keep all 48 terms and apply the right
    # Majorana before computing the sign of the left one. Gaussian integers.
    w, terms = original_data()
    result = []
    for p in (1, 2):
        out = {}
        for a, sign, u, odd_u, v, odd_v in terms:
            sign *= x[a]
            left = (1 << (u+odd_u))-1
            right = (1 << (v+odd_v))-1
            phase = (1+odd_u+odd_v) % 4
            for mask, (r, i) in w.items():
                mid = mask ^ (1 << v)
                target = mid ^ (1 << u)
                parity = (mask & right).bit_count() + (mid & left).bit_count()
                c = -sign if parity % 2 else sign
                if phase == 1:
                    r, i = -i, r
                elif phase == 2:
                    r, i = -r, -i
                elif phase == 3:
                    r, i = i, -r
                R, I = out.get(target, (0, 0))
                out[target] = (R+c*r, I+c*i)
        w = {j: z for j, z in out.items() if z != (0, 0)}
        result.append(F(sum(r*r+i*i for r, i in w.values()), 8072064 * 2**p))
    return result


def check(x):
    s, u, v = invariants(x)
    h = H(x)
    t2, t4, t6 = trace_moments(h)
    assert (t2, t4, t6) == (16*s, 736*s*s, 54016*s**3 + 1536*v)
    m = seed_moments(h)
    assert direct(x) == m[:2]
    assert m[1] == F(48512, 33)*s*s + F(14568, 11)*u
    assert m == [polynomial(d, (s, u, v)) for d in range(2, 13, 2)]
    assert recover(t2, t6, m[1]) == (s, u, v)
    assert m[0] == F(80, 3)*s
    assert (m[2] - F(297640960, 3003)*s**3 - F(278873520, 1001)*s*u)*F(91, 24868000) == v
    return dict(x=x, suv=(s, u, v), charpoly=characteristic(h),
                trace_K_246=[str(t) for t in (t2, t4, t6)], seed_Y_even=list(map(str, m)))


def main():
    cases = [check(x) for x in [(1, 10, 12), (2, 4, 15)]]
    left, right = cases
    assert left["charpoly"] == right["charpoly"] == (1, 0, -980, -1920)
    assert left["trace_K_246"] == right["trace_K_246"]
    assert left["seed_Y_even"][0] == right["seed_Y_even"][0]
    assert all(a != b for a, b in zip(left["seed_Y_even"][1:], right["seed_Y_even"][1:]))
    delta = F(left["seed_Y_even"][1]) - F(right["seed_Y_even"][1])
    assert delta == F(14568, 11)*(left["suv"][1]-right["suv"][1])
    for key, rows in raw["fixture_results"].items():
        x = tuple(map(int, key.split(",")))
        t2, _, t6 = trace_moments(H(x))
        assert recover(t2, t6, F(rows[1]["Y_even_moment"])) == invariants(x)
    assert len(raw["fixture_results"]) == 10
    print(json.dumps(dict(cases=cases, seed4_delta=str(delta), direct_packed_checks=4, archived_inverse_checks=10),
                     indent=2))


if __name__ == "__main__":
    main()
