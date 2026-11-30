"""Literal degree-five fixed52 Gram and nu control on an integer oblique fixture."""
import hashlib
import json
from fractions import Fraction
from functools import cache
from pathlib import Path

import numpy as np

from local_beta_sparse import (
    H3, K, N, SCALE, Z, add, dphi, make_tensor, phi, primitive, seed, times,
)


ROOT = Path(__file__).resolve().parent
SECTIONS = ("0,5", "1,5")
DENOMINATOR = SCALE**2 * 16**2 * N * 2


def read_pinned(name, pin):
    raw = (ROOT / name).read_bytes()
    blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    if blob != pin:
        raise ValueError(f"Unexpected {name} blob {blob}")
    return json.loads(raw)


def spatial_trace(tensor):
    trace = np.einsum("abciik->abck", tensor)
    eye = np.eye(9, dtype=np.int64)
    return (
        np.einsum("ij,abck->abcijk", eye, trace)
        + np.einsum("ik,abcj->abcijk", eye, trace)
        + np.einsum("jk,abci->abcijk", eye, trace)
    )


def literal_tensor(x):
    # Symmetrize the colors of the raw coordinate cube, keeping its slots.
    raw = np.einsum("ai,bj,ck->abcijk", x, x, x)
    color = sum(raw.transpose(*order, 3, 4, 5) for order in (
        (0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0),
    ))
    trace = np.einsum("aacijk->cijk", color)
    eye = np.eye(3, dtype=np.int64)
    color_trace = (
        np.einsum("ab,cijk->abcijk", eye, trace)
        + np.einsum("ac,bijk->abcijk", eye, trace)
        + np.einsum("bc,aijk->abcijk", eye, trace)
    )
    return spatial_trace(5 * color - color_trace)


def flatten(tensor):
    return tensor.transpose(0, 3, 1, 4, 2, 5).reshape(27, 27, 27)


def executed_tensor(x, coord=None):
    result = np.zeros((27, 27, 27), dtype=np.int64)
    for p, middle in make_tensor(x, coord).items():
        for q, right_terms in middle.items():
            for value, r in right_terms:
                result[p, q, r] = value
    return result


def check_tensor(x):
    expected = flatten(literal_tensor(x))
    assert np.array_equal(executed_tensor(x), expected)
    assert np.any(expected)
    derivatives = []
    for a in range(3):
        for i in range(9):
            direction = np.zeros_like(x)
            direction[a, i] = 1
            # Centered difference with the cubic contribution removed.
            twice = flatten(literal_tensor(x+direction)
                            - literal_tensor(x-direction) - 2*literal_tensor(direction))
            value = executed_tensor(x, (a, i))
            assert np.array_equal(2*value, twice), (a, i)
            derivatives.append(value)
    euler = sum(x.flat[k]*value for k, value in enumerate(derivatives))
    assert np.array_equal(euler, 3*expected)
    return {"ordered_slots_per_value": 27**3, "directions": len(derivatives)}


def linear_combination(terms):
    active = [(coefficient * content, vector)
              for coefficient, (vector, content) in terms
              if coefficient and len(vector[0])]
    masks = np.unique(np.concatenate([vector[0] for _, vector in active]))
    real, imag = np.zeros(len(masks), dtype=object), np.zeros(len(masks), dtype=object)
    for coefficient, (where, re, im) in active:
        indices = np.searchsorted(masks, where)
        real[indices] += coefficient * re.astype(object)
        imag[indices] += coefficient * im.astype(object)
    return masks, real, imag


def inner_real(left, right):
    _, left_idx, right_idx = np.intersect1d(
        left[0], right[0], assume_unique=True, return_indices=True)
    real = left[1][left_idx] * right[1][right_idx]
    imag = left[2][left_idx] * right[2][right_idx]
    return Fraction(sum(real) + sum(imag), DENOMINATOR)


def main():
    manifest = read_pinned("LITERAL_FIXED52_TRIAL_001.json", "1737fd8df46d561530ccc7b8cd3d7f3bc223148d")
    fit = read_pinned("reconstruction_13fit_2hold.json", "aef623abeed41d60c3c5ce1462c26a4582364964")
    # Five times the color rotation of diag(1,2,3), with a right spatial
    # quarter-turn moving the first column into inactive spatial axis 3.
    x = np.array(((0, -8, 0, 3, 0, 0, 0, 0, 0),
                  (0,  6, 0, 4, 0, 0, 0, 0, 0),
                  (0,  0,15, 0, 0, 0, 0, 0, 0)), dtype=np.int64)
    tensor_checks = check_tensor(x)
    g = x @ x.T
    g2 = g @ g
    s = int(np.trace(g))
    u = (s*s-int(np.trace(g2)))//2
    v = int(g[0, 0]*(g[1, 1]*g[2, 2] - g[1, 2]*g[2, 1])
            - g[0, 1]*(g[1, 0]*g[2, 2] - g[1, 2]*g[2, 0])
            + g[0, 2]*(g[1, 0]*g[2, 1] - g[1, 1]*g[2, 0]))
    identity = np.eye(3, dtype=np.int64)
    invariants = (s, u, v)
    invariant_gradients = (2*x, 2*(s*identity-g) @ x, 2*(g2-s*g+u*identity) @ x)
    assert (s, u, v) == (350, 30625, 562500)
    assert g[0, 1] != 0
    rows = [r for r in manifest["rows"] if r["degree"] == 5]
    assert {r["seed"] for r in rows} == {"S", "Phi", "H3"}
    z = Z(x)
    source = {"S": primitive(seed, SCALE), "Phi": primitive(phi(x)), "H3": primitive(H3(x))}

    @cache
    def core(kind, p):
        return times(core(kind, p-1), z) if p else source[kind]

    @cache
    def deriv(kind, p, a, i):
        if p:
            return add(times(core(kind, p-1), K[9*a+i]), times(deriv(kind, p-1, a, i), z))
        if kind == "S":
            return (np.empty(0, dtype=np.int32), np.empty(0, dtype=np.int64),
                    np.empty(0, dtype=np.int64)), 1
        direction = np.zeros_like(x)
        direction[a, i] = 1
        return primitive(dphi(x, direction) if kind == "Phi" else H3(x, (a, i)))

    def monomial(exponents):
        a, b, c = exponents
        return invariants[0]**a * invariants[1]**b * invariants[2]**c

    def monomial_derivative(exponents, a, i):
        total = 0
        for k, exponent in enumerate(exponents):
            if exponent:
                reduced = list(exponents)
                reduced[k] -= 1
                total += exponent * monomial(reduced) * int(invariant_gradients[k][a, i])
        return total

    def section(width, coord=None):
        terms = []
        for r in rows:
            if r["width"] != width:
                continue
            kind, p, exponents = r["seed"], r["power"], r["exponents"]
            degree = p + (0 if kind == "S" else 3)
            scaled = int(r["coefficient"]) * 2**(4-degree//2)
            if coord is None:
                terms.append((scaled*monomial(exponents), core(kind, p)))
            else:
                a, i = coord
                terms.append((scaled*monomial(exponents), deriv(kind, p, a, i)))
                terms.append((scaled*monomial_derivative(exponents, a, i), core(kind, p)))
        return linear_combination(terms)

    def polynomial(family, pair, entry=None):
        record = next(r for r in fit["records"][family] if r["pair"] == list(pair))
        total = Fraction(0)
        powers = (np.eye(3, dtype=np.int64), g, g2)
        for term in record["coefficients"]:
            a, b, c = term["exponents"]
            coefficient = Fraction(term["coefficient"]) * s**a * u**b * v**c
            if entry is not None:
                coefficient *= int(powers[term["G_power"]][entry])
            total += coefficient
        return total

    fields = [section(w) for w in range(2)]
    mass = {}
    for l, r in ((0, 0), (0, 1), (1, 1)):
        value = inner_real(fields[l], fields[r])
        assert value == polynomial("mass", (SECTIONS[l], SECTIONS[r]))
        mass[f"{l},{r}"] = str(value)

    def offdiagonal(a, b, l, r):
        return sum(int(x[a,i])*inner_real(fields[l], section(r, (b, i)))
                   for i in range(9) if x[a,i])

    forward = offdiagonal(0, 1, 0, 1)
    reverse = offdiagonal(1, 0, 1, 0)
    assert forward == polynomial("nu", SECTIONS, (0, 1))
    assert reverse == polynomial("nu", SECTIONS[::-1], (1, 0))
    assert forward and reverse
    print(json.dumps({
        "tensor": tensor_checks, "x": x.tolist(), "gram": g.tolist(),
        "degree_five_mass": mass, "ordered_nu_offdiagonal": {
            "width0_width1_color01": str(forward), "width1_width0_color10": str(reverse),
        },
        "drop_offdiagonal_control_detected": bool(forward and reverse),
    }, indent=2))


if __name__ == "__main__":
    main()
