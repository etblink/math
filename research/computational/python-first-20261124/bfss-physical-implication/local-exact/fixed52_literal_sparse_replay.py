"""Replay source-derived FIXED52 contractions with exact sparse integer arithmetic.

Build fixed52_sparse_exact.so beside this script, then run:
    python fixed52_literal_sparse_replay.py ARCHIVE.zip OUTPUT_DIRECTORY TAG...
"""

import argparse
import ctypes as ct
import io
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path
from typing import NamedTuple
from zipfile import ZipFile

import numpy as np

from fixed52_derivative_aggregation_control import blob, representative, verify

COORDINATES = tuple(product(range(3), range(9)))
SEED_NORM_SQUARED = 8072064
DENOMINATOR = 330**2 * 256 * SEED_NORM_SQUARED
WORDS = ("JIIJ", "JIJX", "JXJZ", "JZJZ", "JJIZ", "JJXX", "JJZX", "XIII", "ZIII")


class Primitive(NamedTuple):
    masks: np.ndarray
    real: np.ndarray
    imag: np.ndarray
    content: int
    bound: int


class Section(NamedTuple):
    masks: np.ndarray
    real: np.ndarray
    imag: np.ndarray
    limbs: int


class NativeArithmetic:
    def __init__(self, evaluate_parity_zeros):
        library = Path(__file__).with_name("fixed52_sparse_exact.so").resolve()
        self.lib = ct.CDLL(str(library))
        p, n, large, signed, small = (
            ct.c_void_p, ct.c_size_t, ct.c_uint64, ct.c_int64, ct.c_uint,
        )
        signatures = {
            "create_accumulator": (p, []),
            "free_accumulator": (None, [p]),
            "add_vector": (None, [p, p, p, p, n, large, signed]),
            "add_action": (None, [p, p, p, p, n, p, n]),
            "collect": (n, [p]),
            "collect_primitive": (n, [p]),
            "take_primitive": (None, [p, p, p, p]),
            "take_section": (None, [p, p, p, p, small]),
            "inner": (None, [p, p, p, n, small, p, p, p, n, small, p]),
        }
        for name, (restype, argtypes) in signatures.items():
            function = getattr(self.lib, name)
            function.restype, function.argtypes = restype, argtypes
        self.acc = self.lib.create_accumulator()
        self.stats = Counter()
        self.evaluate_parity_zeros = evaluate_parity_zeros

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.lib.free_accumulator(self.acc)

    def primitive(self, content):
        size = self.lib.collect_primitive(self.acc)
        masks = np.empty(size, np.uint32)
        real = np.empty(size, np.int64)
        imag = np.empty(size, np.int64)
        self.lib.take_primitive(self.acc, masks.ctypes.data, real.ctypes.data, imag.ctypes.data)
        self.stats["max_primitive_support"] = max(size, self.stats["max_primitive_support"])
        return normalize(masks, real, imag, content)

    def add_vector(self, coefficient, vector):
        masks, real, imag, _, _ = vector
        low, high = coefficient & ((1 << 64) - 1), coefficient >> 64
        self.lib.add_vector(
            self.acc, masks.ctypes.data, real.ctypes.data, imag.ctypes.data, len(masks), low, high
        )

    def lin(self, terms):
        parts = [(coefficient * v.content, v) for coefficient, v in terms if coefficient and v.bound]
        common = gcd(*(c for c, _ in parts)) or 1
        scaled = [(c // common, v) for c, v in parts]
        bound = sum(abs(c) * v.bound for c, v in scaled)
        self.check_primitive(bound)
        for coefficient, vector in scaled:
            self.add_vector(coefficient, vector)
        return self.primitive(common)

    def apply(self, operator, vector):
        terms, norm = operator
        self.check_primitive(vector.bound * norm)
        masks, real, imag, content, _ = vector
        self.lib.add_action(
            self.acc, masks.ctypes.data, real.ctypes.data, imag.ctypes.data,
            len(masks), terms.ctypes.data, len(terms)
        )
        return self.primitive(content)

    def check_primitive(self, bound):
        assert bound < 2**62, ("primitive overflow guard", bound)
        self.stats["primitive_calls"] += 1
        self.stats["max_primitive_bound"] = max(bound, self.stats["max_primitive_bound"])

    def section(self, terms):
        parts = [(coefficient * v.content, v) for coefficient, v in terms if coefficient and v.bound]
        bound = sum(abs(c) * v.bound for c, v in parts)
        assert bound < 2**126, ("group overflow guard", bound)
        self.stats["max_section_bound"] = max(bound, self.stats["max_section_bound"])
        for coefficient, vector in parts:
            self.add_vector(coefficient, vector)
        size = self.lib.collect(self.acc)
        limbs = max(1, (bound.bit_length() + 29) // 30)
        masks = np.empty(size, np.uint32)
        real = np.empty((size, limbs), np.int32)
        imag = np.empty((size, limbs), np.int32)
        self.lib.take_section(self.acc, masks.ctypes.data, real.ctypes.data, imag.ctypes.data, limbs)
        self.stats["max_section_support"] = max(size, self.stats["max_section_support"])
        return Section(masks, real, imag, limbs)

    def contraction(self, left, right, degrees, odd_operator=False, scale=Fraction(1)):
        parity_zero = (sum(degrees) + odd_operator) % 2
        if parity_zero and not self.evaluate_parity_zeros:
            self.stats["analytical_parity_zeros"] += 1
            return Fraction(0)
        lanes = left.limbs + right.limbs - 1
        words = (ct.c_uint64 * (lanes * 4))()
        inputs = []
        for masks, re, im, limbs in (left, right):
            inputs.extend((masks.ctypes.data, re.ctypes.data, im.ctypes.data, len(masks), limbs))
        self.lib.inner(*inputs, words)
        real, imag = (decode_lanes(words, lanes, start) for start in (0, 2))
        assert imag == 0, (degrees, imag)
        if parity_zero:
            assert real == 0, (degrees, real)
            return Fraction(0)
        factor = 2 if odd_operator else 1 + degrees[0] % 2
        return Fraction(real, DENOMINATOR * factor) * scale


def decode_lanes(words, lanes, start):
    value = 0
    for k in reversed(range(lanes)):
        low, high = words[4*k + start], words[4*k + start + 1]
        if high >= 1 << 63:
            high -= 1 << 64
        value = (value << 30) + (high << 64) + low
    return value


def normalize(masks, real, imag, content):
    if not len(masks):
        return Primitive(masks, real, imag, 1, 0)
    common = int(np.gcd(np.gcd.reduce(real), np.gcd.reduce(imag)))
    assert common > 0
    if common != 1:
        real //= common
        imag //= common
    bound = max(int(np.max(np.abs(real))), int(np.max(np.abs(imag))))
    return Primitive(masks, real, imag, content * common, bound)


def seed_vector(archive):
    data = archive.read("replay/source_seed_integer.npz")
    assert blob(data) == "91c57e1f3f1e856a51bbc11dbb5a01ee9099ecc0"
    with np.load(io.BytesIO(data), allow_pickle=False) as arrays:
        order = np.argsort(arrays["masks"])
        masks = arrays["masks"][order].astype(np.uint32)
        real, imag = (arrays[k][order].astype(np.int64) for k in ("real", "imag"))
    assert len(masks) == 19136 and masks[-1] < 1 << 24 and np.all(masks[1:] > masks[:-1])
    assert sum(int(x)**2 for values in (real, imag) for x in values) == SEED_NORM_SQUARED
    return normalize(masks, real, imag, 1)


def gamma_matrices():
    pauli = {
        "I": np.eye(2, dtype=np.int64),
        "X": np.array([[0, 1], [1, 0]], dtype=np.int64),
        "Z": np.diag([1, -1]),
        "J": np.array([[0, 1], [-1, 0]], dtype=np.int64),
    }
    matrices = []
    for word in WORDS:
        matrix = np.ones((1, 1), np.int64)
        for letter in word:
            matrix = np.kron(matrix, pauli[letter])
        matrices.append(matrix)
    eye = np.eye(16, dtype=np.int64)
    for i, j in product(range(9), repeat=2):
        assert np.array_equal(matrices[i] @ matrices[j] + matrices[j] @ matrices[i], 2 * (i == j) * eye)
    return matrices


def bilinear(a, b, spin, phase=0):
    terms = {}
    for j, k in zip(*np.nonzero(spin), strict=True):
        j_mode, k_mode = 3*(j//2) + a, 3*(k//2) + b
        j_parity = (1 << (j_mode + j % 2)) - 1
        k_parity = (1 << (k_mode + k % 2)) - 1
        power = int(phase + j % 2 + k % 2 + 2 * bool(j_parity & (1 << k_mode)))
        real, imag = ((1, 0), (0, 1), (-1, 0), (0, -1))[power % 4]
        coefficient = int(spin[j, k])
        term = (int((1 << j_mode) ^ (1 << k_mode)), int(j_parity ^ k_parity))
        previous = terms.get(term, (0, 0))
        terms[term] = previous[0] + coefficient * real, previous[1] + coefficient * imag
    return terms


def combine(terms):
    expanded = defaultdict(lambda: [0, 0])
    for coefficient, operator in terms:
        coefficient = int(coefficient)
        if coefficient:
            for key, (real, imag) in operator.items():
                expanded[key][0] += coefficient * real
                expanded[key][1] += coefficient * imag
    return dict(expanded)


def packed(operator):
    terms = [(flip, parity, re, im) for (flip, parity), (re, im) in operator.items() if re or im]
    return np.array(terms, dtype=np.int64).reshape(-1, 4), sum(abs(re) + abs(im) for _, _, re, im in terms)


def linear_forms(x, kernels):
    forms = [combine((x[a, i], kernels[a, i]) for a, i in COORDINATES)]
    for a, b in combinations(range(3), 2):
        forms.append(combine(
            [(x[a, i], kernels[b, i]) for i in range(9)] +
            [(-x[b, i], kernels[a, i]) for i in range(9)]
        ))
    return tuple(map(packed, forms))


def outer(a, b, c):
    return np.einsum("ai,bj,ck->abcijk", a, b, c)


def trace_insert(tensor):
    eye = np.eye(tensor.shape[0], dtype=np.int64)
    trace = np.einsum("aac...->c...", tensor)
    return (
        np.einsum("ab,c...->abc...", eye, trace) +
        np.einsum("ac,b...->abc...", eye, trace) +
        np.einsum("bc,a...->abc...", eye, trace)
    )


def h3_tensor(outer_tensor):
    from itertools import permutations

    symmetric = sum(outer_tensor.transpose(p + (3, 4, 5)) for p in permutations(range(3)))
    color = 5 * symmetric - trace_insert(symmetric)
    return trace_insert(color.transpose(3, 4, 5, 0, 1, 2)).transpose(3, 4, 5, 0, 1, 2)


def h3(arith, tensor, kernels, first):
    outer_terms = []
    for a, i in COORDINATES:
        inner_terms = []
        for b, j in COORDINATES:
            inputs = [(int(tensor[a,b,c,i,j,k]), first[c,k])
                      for c, k in COORDINATES if tensor[a,b,c,i,j,k]]
            if inputs:
                inner_terms.append((1, arith.apply(kernels[b,j], arith.lin(inputs))))
        if inner_terms:
            outer_terms.append((1, arith.apply(kernels[a,i], arith.lin(inner_terms))))
    return arith.lin(outer_terms)


def invariant_values(x, e):
    gram, derivative = x @ x.T, e @ x.T + x @ e.T
    s, ds = int(gram.trace()), int(derivative.trace())
    u = (s*s - int((gram @ gram).trace())) // 2
    du = s*ds - int((gram @ derivative).trace())
    return s, ds, u, du


def powers(arith, rows, zeroth, operator, previous=None, derivative_operator=None):
    result = dict(zeroth)
    for seed_type, power in zeroth:
        assert power == 0
        max_power = max(r["power"] for r in rows if r["seed"] == seed_type)
        for n in range(max_power):
            key = (seed_type, n)
            vector = arith.apply(operator, result[key])
            if previous is not None:
                vector = arith.lin([(1, vector), (1, arith.apply(derivative_operator, previous[key]))])
            result[seed_type, n + 1] = vector
    return result


def section_parts(rows, s, u, ds=0, du=0):
    values, derivatives = defaultdict(list), defaultdict(list)
    for row in rows:
        a, b, det = row["exponents"]
        assert det == 0
        f, p = core = (row["seed"], row["power"])
        degree = p if f == "S" else p + 3
        assert row["degree"] == degree + 2*a + 4*b
        coefficient = int(row["coefficient"]) * 2**(4 - degree//2)
        q = s**a * u**b
        dq = (a*s**(a-1)*ds*u**b if a else 0) + (b*s**a*u**(b-1)*du if b else 0)
        section = f'{row["width"]},{row["degree"]}'
        values[section].append((core, coefficient*q))
        derivatives[section].append((core, coefficient*dq))
    return values, derivatives


def grouped(arith, parts, primitives, derivative_parts=None, initial=None, operator=None):
    if operator is not None:
        nonzero = {key for terms in parts.values() for key, coefficient in terms if coefficient}
        primitives = {key: arith.apply(operator, primitives[key]) for key in sorted(nonzero)}
    result = {}
    for label, weights in parts.items():
        terms = [(c, primitives[k]) for k, c in weights if c]
        if derivative_parts is not None:
            terms.extend((c, initial[k]) for k, c in derivative_parts[label] if c)
        result[label] = arith.section(terms)
    return result


def cv_operator(x, matrices):
    terms = []
    for c, i in COORDINATES:
        if not x[c,i]:
            continue
        for j, k in combinations(range(9), 2):
            for a in range(3):
                b, d = (a+1)%3, (a+2)%3
                cross = x[b,j]*x[d,k] - x[d,j]*x[b,k]
                if cross:
                    terms.append((x[c,i]*cross, bilinear(c, a, matrices[i] @ matrices[j] @ matrices[k], 1)))
    return packed(combine(terms))


def tangent_generator(diag, coordinate, matrices):
    a, i = coordinate
    if a == i:
        return None
    p, q = sorted(coordinate)
    spin = combine(
        (1, bilinear(c, c, matrices[p] @ matrices[q])) for c in range(3)
    )
    if i >= 3:
        return (packed(spin), -8 * diag[a]) if diag[a] else None

    xp, xq = diag[p], diag[q]
    delta = xq*xq - xp*xp
    if not delta:
        return None
    color = bilinear(p, q, np.eye(16, dtype=np.int64))
    coefficients = (4*xq, xp) if a == p else (4*xp, xq)
    return packed(combine(zip(coefficients, (color, spin), strict=True))), 8 * delta


def tangent_core(arith, base, generator):
    operator, divisor = generator
    derivatives = {}
    for key, state in base.items():
        derivative = arith.apply(operator, state)
        if derivative.bound:
            content, remainder = divmod(derivative.content, divisor)
            assert not remainder, ("inexact tangent division", key, divisor)
            derivative = derivative._replace(content=content)
        derivatives[key] = derivative
    return derivatives


def coordinate_jet(arith, rows, x, coordinate, kernels, kernel_terms, first, forms, wave, base):
    e = np.zeros_like(x)
    e[coordinate] = 1
    s, ds, u, du = invariant_values(x, e)
    dforms = linear_forms(e, kernel_terms)
    dw = first[coordinate]
    derivative_tensor = h3_tensor(outer(e,x,x) + outer(x,e,x) + outer(x,x,e))
    dh = h3(arith, derivative_tensor, kernels, first)
    product_rule = []
    for l, dl in zip(forms, dforms, strict=True):
        product_rule.extend([
            arith.apply(dl, arith.apply(l, wave)),
            arith.apply(l, arith.apply(dl, wave)),
            arith.apply(l, arith.apply(l, dw)),
        ])
    dphi = arith.lin([(660*160*ds, wave), (660*160*s, dw)] + [(-660, v) for v in product_rule])
    zero = arith.lin([])
    derivative_core = powers(
        arith, rows, {("S",0): zero, ("Phi",0): dphi, ("H3",0): dh},
        forms[0], previous=base, derivative_operator=dforms[0],
    )
    parts, dparts = section_parts(rows, s, u, ds, du)
    return grouped(arith, parts, derivative_core, derivative_parts=dparts, initial=base)


def parse_pairs(records, label):
    return [tuple(pair) for pair in records[label]]


def degrees(pair):
    return tuple(int(label.split(",")[1]) for label in pair)


def replay(archive, tag, fixture, direct=False, selected=None):
    def read(name):
        return json.loads(archive.read("replay/" + name + ".json"))

    diag = list(map(int, tag))
    x = np.zeros((3, 9), np.int64)
    x[range(3), range(3)] = diag
    rows = json.loads(archive.read("LITERAL_FIXED52_TRIAL_001.json"))["rows"]
    assert len(rows) == 52
    matrices, seed = gamma_matrices(), seed_vector(archive)
    kernel_terms = {(a,i): bilinear((a+1)%3, (a+2)%3, matrices[i], 1) for a, i in COORDINATES}
    kernels = {coordinate: packed(op) for coordinate, op in kernel_terms.items()}
    sym_target = read(f"canonical_{tag}_static")
    aggregate = read(f"canonical_{tag}_aggregate")
    raw_static = read(f"full_{tag}_static")
    symmetric = parse_pairs(sym_target, "sym")
    ordered = parse_pairs(aggregate, "ordered")
    assert len(symmetric) == 136 and len(ordered) == 256
    assert symmetric == parse_pairs(raw_static, "sym") == parse_pairs(aggregate, "sym")
    assert ordered == parse_pairs(raw_static, "ordered")
    all_weights = fixture["reduced_multiplicities"]
    weights = all_weights if selected is None else {
        direction: weight for direction, weight in all_weights.items() if direction in selected
    }
    assert weights and (selected is None or selected == weights.keys())

    counts, nonzero = Counter(), Counter()
    raw_counts, raw_nonzero = Counter(), Counter()
    routes = {}
    aggregates = {"tau": [Fraction(0)] * len(symmetric), "beta": [Fraction(0)] * len(ordered)}
    diagonal = {}

    def verify_values(kind, actual, targets, direction=None):
        totals, nonzeros = (counts, nonzero) if direction is None else (raw_counts, raw_nonzero)
        for j, (a, t) in enumerate(zip(actual, targets, strict=True)):
            assert a == Fraction(t), (tag, direction, kind, j, a, t)
            totals[kind] += 1
            nonzeros[kind] += a != 0

    with NativeArithmetic(evaluate_parity_zeros=direct) as arith:
        first = {coordinate: arith.apply(op, seed) for coordinate, op in kernels.items()}
        forms = linear_forms(x, kernel_terms)
        wave = arith.apply(forms[0], seed)
        t = h3_tensor(outer(x,x,x))
        h = h3(arith, t, kernels, first)
        s, _, u, _ = invariant_values(x, np.zeros_like(x))
        phi = arith.lin(
            [(660*160*s, wave)] + [(-660, arith.apply(l, arith.apply(l, wave))) for l in forms]
        )
        base = powers(
            arith, rows, {("S",0): arith.lin([(330, seed)]), ("Phi",0): phi, ("H3",0): h},
            forms[0],
        )
        parts, _ = section_parts(rows, s, u)
        assert len(parts) == 16
        states = grouped(arith, parts, base)
        print(f"{tag} base", file=sys.stderr, flush=True)
        for family, operator in (("mass", None), ("y", forms[0]), ("v", cv_operator(x, matrices))):
            right = states if operator is None else grouped(arith, parts, base, operator=operator)
            values = [
                arith.contraction(states[l], right[r], degrees((l,r)), odd_operator=operator is not None)
                for l, r in symmetric
            ]
            verify_values(family, values, sym_target[family])
            del right
        print(f"{tag} static", file=sys.stderr, flush=True)

        for direction, multiplicity in weights.items():
            a, i = coordinate = tuple(map(int, direction))
            generator = None if direct else tangent_generator(diag, coordinate, matrices)
            if generator is None:
                derivative = coordinate_jet(
                    arith, rows, x, coordinate, kernels, kernel_terms, first, forms, wave, base
                )
                routes[direction] = "literal"
            else:
                derivative = grouped(arith, parts, tangent_core(arith, base, generator))
                routes[direction] = "tangent"
            b2 = packed(combine(
                (x[c,j], bilinear(c, a, matrices[j] @ matrices[i]))
                for c, j in COORDINATES if (c,j) != coordinate and x[c,j]
            ))
            b_action = grouped(arith, parts, base, operator=b2)
            tau = [arith.contraction(derivative[l], derivative[r], degrees((l,r))) for l, r in symmetric]
            if a == i or direct:
                nu = [arith.contraction(states[l], derivative[r], degrees((l,r))) for l, r in ordered]
            else:
                # A signed stabilizer fixes D and reverses an off-diagonal
                # coordinate, so its inner product with the section is zero.
                nu = [Fraction(0)] * len(ordered)
                arith.stats["analytical_off_diagonal_nu_zeros"] += len(ordered)
            beta = [
                arith.contraction(b_action[l], derivative[r], degrees((l,r)), scale=Fraction(-1,2))
                for l, r in ordered
            ]
            raw = read(f"full_{tag}_{direction}")
            assert raw["diag"] == diag and raw["coord"] == [a, i]
            for family, values in (("tau", tau), ("nu", nu), ("beta", beta)):
                verify_values(family, values, raw[family], direction)
            for family, values in (("tau", tau), ("beta", beta)):
                aggregates[family] = [
                    prior + multiplicity * value
                    for prior, value in zip(aggregates[family], values, strict=True)
                ]
            if a == i:
                t = [
                    arith.contraction(states[l], b_action[r], degrees((l,r)), scale=Fraction(diag[a],2))
                    for l, r in ordered
                ]
                verify_values("t", t, raw["t"], direction)
                diagonal[direction] = ([diag[a]*v for v in nu], t)
            print(f"{tag} direction {direction} × {multiplicity}", file=sys.stderr, flush=True)
            del derivative, b_action

        if weights == all_weights:
            for family in aggregates:
                verify_values(family, aggregates[family], aggregate[family])
            for a, xa in enumerate(diag):
                target = read(f"canonical_{tag}_{a}{a}")
                assert parse_pairs(target, "ordered") == ordered and target["coord"] == [a, a]
                if xa:
                    direction = representative(diag, (a,a), compressed=True, include_zero_columns=0 in diag)
                    nu, t = diagonal[direction]
                else:
                    nu = t = [0] * len(ordered)
                verify_values("nu", nu, [xa*Fraction(value) for value in target["nu"]])
                verify_values("t", t, target["t"])
        return {
            "fixture": tag, "role": fixture["role"], "multiplicities": weights,
            "canonical_comparisons": counts, "nonzero_canonical_comparisons": nonzero,
            "canonical_total": sum(counts.values()),
            "raw_direction_comparisons": raw_counts,
            "nonzero_raw_direction_comparisons": raw_nonzero,
            "direction_routes": routes,
            "bounds": arith.stats,
        }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this verifier with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("tags", nargs="+")
    parser.add_argument("--direct", action="store_true", help="differentiate every representative literally")
    parser.add_argument("--direction", action="append", help="verify just this direction, may be repeated")
    args = parser.parse_args()
    output, tags = args.output, args.tags
    output.mkdir(parents=True, exist_ok=True)
    fixtures = verify(args.archive)["fixtures"]
    assert tags and len(set(tags)) == len(tags) and set(tags) <= fixtures.keys()
    selected = set(args.direction) if args.direction else None
    assert selected is None or len(tags) == 1, "Specify one fixture with --direction."
    with ZipFile(args.archive) as archive:
        for tag in tags:
            result = replay(archive, tag, fixtures[tag], direct=args.direct, selected=selected)
            suffix = "" if selected is None else "_" + "-".join(sorted(selected))
            destination = output / f"literal_{tag}{suffix}.json"
            candidate = destination.with_suffix(".tmp")
            candidate.write_text(json.dumps(result, indent=2) + "\n")
            candidate.replace(destination)
