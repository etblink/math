"""Check FIXED52's frozen directional aggregation without using replay code.

Usage: python fixed52_derivative_aggregation_control.py ARCHIVE.zip
"""

import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
from zipfile import ZipFile

ZIP_SHA = "049469a0b3fe72849708a001906412efdc8ed965958e4f2302804408eecf2608"
RECON_BLOB = "aef623abeed41d60c3c5ce1462c26a4582364964"
COORDINATES = tuple(product(range(3), range(9)))
REPLAY_COORDINATES = tuple(product(range(3), range(4)))

if not __debug__:
    raise RuntimeError("Run this verifier with assertions enabled.")


def blob(data):
    prefix = b"blob " + str(len(data)).encode() + b"\0"
    return hashlib.sha1(prefix + data).hexdigest()


def key(coordinate):
    return "".join(map(str, coordinate))


def parity(permutation):
    return (-1) ** sum(a > b for a, b in combinations(permutation, 2))


def signed_permutation_lift(diag, color, spatial):
    """Give determinant-one signed permutations fixing the fixture."""
    color_signs = [parity(color), 1, 1]
    spatial_signs = color_signs + [1] * 6
    spatial_signs[8] = parity(spatial) * parity(color)
    assert parity(color) * color_signs[0] == 1
    assert parity(spatial) * color_signs[0] * spatial_signs[8] == 1
    for a, i in COORDINATES:
        before = diag[a] if a == i else 0
        after = diag[color[a]] if color[a] == spatial[i] else 0
        assert color_signs[a] * spatial_signs[i] * before == after
    return color_signs, spatial_signs


def representative(diag, coordinate, compressed, include_zero_columns=False):
    a, i = coordinate
    color_permutations = permutations(range(3)) if compressed else [(0, 1, 2)]
    candidates = []
    for color in color_permutations:
        if any(diag[j] != diag[color[j]] for j in range(3)):
            continue
        spatial = list(color) + list(range(3, 9))
        if include_zero_columns:
            unused = [j for j in range(9) if j >= 3 or diag[j] == 0]
            for j in unused:
                spatial[j] = j
            if i in unused:
                spatial[unused[0]], spatial[i] = spatial[i], spatial[unused[0]]
        elif i >= 3:
            spatial[3], spatial[i] = spatial[i], spatial[3]
        csign, ssign = signed_permutation_lift(diag, color, spatial)
        image = (color[a], spatial[i])
        assert image in REPLAY_COORDINATES
        # Both factors in tau and beta carry this coordinate's sign.
        assert (csign[a] * ssign[i]) ** 2 == 1
        candidates.append(image)
    return key(min(candidates))


def tangent_route(diag, coordinate):
    """Check the archived infinitesimal formula by applying it to the base."""
    a, i = coordinate
    if a == i:
        return "literal", False
    p, q = sorted(coordinate)
    if i >= 3:
        if diag[a] == 0:
            return "literal", False
        # The spatial generator is orientation +J with J[p,q]=+1.
        spatial_velocity = -diag[a]
        spatial_weight = Fraction(-1, diag[a])
        assert spatial_weight * spatial_velocity == 1
        return "tangent", (-spatial_weight) * spatial_velocity != 1

    u, w = diag[p], diag[q]
    delta = w * w - u * u
    if delta == 0:
        return "literal", False
    color_weight = Fraction(w if a == p else u, delta)
    spatial_weight = Fraction(u if a == p else w, delta)
    # These are coefficients of (J D) and (-D J). Their two entries
    # are listed in order (p,q), (q,p).
    color_velocity = (w, -u)
    spatial_velocity = (-u, w)
    target = (int(a == p), int(a == q))
    assert tuple(
        color_weight * c + spatial_weight * s
        for c, s in zip(color_velocity, spatial_velocity, strict=True)
    ) == target
    wrong = tuple(
        color_weight * c - spatial_weight * s
        for c, s in zip(color_velocity, spatial_velocity, strict=True)
    )
    return "tangent", wrong != target


def audit_fixture(tag, load, reconstruction):
    diag = list(map(int, tag))
    directory = "replay/"
    prefix = directory + f"full_{tag}_"
    audit = load(directory + f"full_audit_{tag}.json", reconstruction["inputs"][tag])
    static = load(prefix + "static.json", audit["raw_static_sha"])
    canonical_prefix = directory + f"canonical_{tag}_"
    aggregate = load(canonical_prefix + "aggregate.json", audit["aggregate_sha"])
    assert audit["diag"] == static["diag"] == aggregate["diag"] == diag
    assert static["sym"] == aggregate["sym"] and static["ordered"] == aggregate["ordered"]

    raw = {}
    route_counts = Counter()
    sign_controls_detected = 0
    for direction, pin in audit["raw_sha"].items():
        coordinate = tuple(map(int, direction))
        assert coordinate in REPLAY_COORDINATES
        source = load(prefix + direction + ".json", pin)
        assert source["diag"] == diag and source["coord"] == list(coordinate)
        route, sign_detected = tangent_route(diag, coordinate)
        assert source["route"] == audit["routes"][direction] == route
        route_counts[route] += 1
        sign_controls_detected += sign_detected
        raw[direction] = source

    compressed = len(raw) < len(REPLAY_COORDINATES)
    expanded = {
        key(coord): representative(diag, coord, compressed)
        for coord in COORDINATES
    }
    weights = Counter(expanded.values())
    assert weights.keys() <= raw.keys() and sum(weights.values()) == 27
    if compressed:
        assert weights == audit["orbit_multiplicities"]
    for coord in REPLAY_COORDINATES:
        direction = key(coord)
        if direction not in raw:
            assert audit["routes"][direction] == "stabilizer:" + expanded[direction]

    # Rank-deficient fixtures also permit independent permutations of the
    # zero spatial columns, including any assigned to zero singular values.
    reduced = expanded
    if 0 in diag:
        reduced = {
            key(coord): representative(diag, coord, compressed=True, include_zero_columns=True)
            for coord in COORDINATES
        }
    reduced_weights = Counter(reduced.values())
    assert reduced_weights.keys() <= raw.keys() and sum(reduced_weights.values()) == 27

    duplicates = Counter()
    zero_column_comparisons = Counter()
    for direction, source in raw.items():
        rep = expanded[direction]
        reduced_rep = reduced[direction]
        comparisons_to_make = []
        if rep != direction:
            comparisons_to_make.append((rep, duplicates))
        if reduced_rep not in (direction, rep):
            comparisons_to_make.append((reduced_rep, zero_column_comparisons))
        for family in ("tau", "beta"):
            for candidate, counts in comparisons_to_make:
                for a, b in zip(source[family], raw[candidate][family], strict=True):
                    assert Fraction(a) == Fraction(b), (tag, direction, candidate, family)
                    counts[family] += 1

    comparisons = Counter()
    dropped_transverse = Counter()
    for family, labels in (("tau", "sym"), ("beta", "ordered")):
        records = {
            direction: list(map(Fraction, source[family]))
            for direction, source in raw.items()
        }
        assert all(len(values) == len(static[labels]) for values in records.values())
        assert len(aggregate[family]) == len(static[labels])
        for j, expected in enumerate(map(Fraction, aggregate[family])):
            total = sum(records[rep][j] for rep in expanded.values())
            assert total == expected, (tag, family, static[labels][j], total, expected)
            assert sum(records[rep][j] * count for rep, count in reduced_weights.items()) == expected
            comparisons[family] += 1
            # Count entries changed by counting only the first transverse
            # column, discarding coordinates with spatial indices 4 through 8.
            truncated = sum(records[expanded[key(coord)]][j] for coord in REPLAY_COORDINATES)
            dropped_transverse[family] += truncated != expected

    diagonal_comparisons = Counter()
    for j in range(3):
        direction = key((j, j))
        target = load(canonical_prefix + direction + ".json", audit["diagonal_sha"][direction])
        assert target["diag"] == diag and target["coord"] == [j, j]
        assert target["ordered"] == static["ordered"]
        for family in ("nu", "t"):
            for a, b in zip(target[family], raw[expanded[direction]][family], strict=True):
                assert Fraction(a) == Fraction(b), (tag, direction, family)
                diagonal_comparisons[family] += 1

    assert sign_controls_detected > 0 and dropped_transverse["tau"] > 0
    return dict(
        role="fit" if tag in reconstruction["fit"] else "excluded_holdout",
        coordinate_representatives=expanded,
        multiplicities=dict(sorted(weights.items())),
        reduced_multiplicities=dict(sorted(reduced_weights.items())),
        raw_routes=route_counts,
        sign_controls_detected=sign_controls_detected,
        comparisons=comparisons,
        redundant_direction_comparisons=dict(duplicates),
        zero_column_comparisons=dict(zero_column_comparisons),
        diagonal_comparisons=diagonal_comparisons,
        dropping_five_transverse_columns_changes=dropped_transverse,
    )


def verify(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == ZIP_SHA
    with ZipFile(path) as archive:
        manifest = json.loads(archive.read("MANIFEST.json"))

        def load(name, expected=None):
            data = archive.read(name)
            pin = manifest[name]
            assert len(data) == pin["bytes"]
            assert hashlib.sha256(data).hexdigest() == pin["sha256"]
            assert blob(data) == pin["git_blob"]
            assert expected is None or expected == pin["git_blob"], name
            return json.loads(data)

        reconstruction = load("replay/reconstruction_13fit_2hold.json", RECON_BLOB)
        tags = reconstruction["fit"] + reconstruction["holdouts"]
        assert len(reconstruction["fit"]) == 13 and len(reconstruction["holdouts"]) == 2
        assert len(set(tags)) == len(tags) and set(tags) == reconstruction["inputs"].keys()
        fixtures = {tag: audit_fixture(tag, load, reconstruction) for tag in tags}
    return dict(
        scope="Exact coordinate transport and aggregation of pinned directional records",
        archive_sha256=ZIP_SHA,
        reconstruction_blob=RECON_BLOB,
        totals={
            field: sum((Counter(fixture[field]) for fixture in fixtures.values()), Counter())
            for field in (
                "raw_routes", "comparisons", "redundant_direction_comparisons",
                "zero_column_comparisons", "diagonal_comparisons",
                "dropping_five_transverse_columns_changes",
            )
        },
        fixtures=fixtures,
    )


if __name__ == "__main__":
    print(json.dumps(verify(Path(sys.argv[1])), indent=2))
