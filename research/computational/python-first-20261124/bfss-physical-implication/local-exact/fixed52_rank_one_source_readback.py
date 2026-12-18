"""Combine independently regenerated rank-one directions into all seven families.

Usage: python fixed52_rank_one_source_readback.py ARCHIVE.zip DIRECTION_RESULTS
"""

import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from fixed52_derivative_aggregation_control import verify


def read_directions(directory, tag, weights):
    receipts, values = {}, {}
    for direction in weights:
        path = directory / f"direct_{tag}_{direction}.json"
        data = path.read_bytes()
        result = json.loads(data)
        assert result["fixture"] == tag and result["coordinate"] == list(map(int, direction))
        assert result["rows"] == 52 and len(set(result["sections"])) == 16
        assert result["stats"]["max_bound"] < 2**62
        records = result["records"]
        indexed = {
            (r["kind"], r["left"], r["right"]): Fraction(r["exact"]) for r in records
        }
        assert len(indexed) == len(records) == sum(result["checks"].values())
        values[direction] = indexed
        receipts[direction] = {
            "sha256": hashlib.sha256(data).hexdigest(),
            "comparisons": result["checks"],
            "nonzero": result["nonzero_checks"],
            "stats": result["stats"],
        }
    return receipts, values


def verify_rank_one(path, directory):
    tag = "001"
    weights = verify(path)["fixtures"][tag]["reduced_multiplicities"]
    receipts, values = read_directions(directory, tag, weights)
    counts, nonzero = Counter(), Counter()

    def check(family, actual, expected):
        assert actual == Fraction(expected), (family, actual, expected)
        counts[family] += 1
        nonzero[family] += actual != 0

    with ZipFile(path) as archive:
        def canonical(suffix):
            return json.loads(archive.read(f"replay/canonical_{tag}_{suffix}.json"))

        static = canonical("static")
        for family in ("mass", "y", "v"):
            for (left, right), expected in zip(static["sym"], static[family], strict=True):
                arguments = family, left, right
                from_source = {v[arguments] for v in values.values()}
                assert len(from_source) == 1
                check(family, from_source.pop(), expected)

        aggregate = canonical("aggregate")
        for family, pairing in (("tau", "sym"), ("beta", "ordered")):
            for (left, right), expected in zip(aggregate[pairing], aggregate[family], strict=True):
                from_source = sum(
                    count * values[direction][family, left, right]
                    for direction, count in weights.items()
                )
                check(family, from_source, expected)

        for a, xa in enumerate(static["diag"]):
            target = canonical(str(a) * 2)
            for i, (left, right) in enumerate(target["ordered"]):
                source_nu = xa * values["22"]["nu", left, right] if xa else 0
                source_t = values["22"]["t", left, right] if xa else 0
                check("nu", source_nu, xa * Fraction(target["nu"][i]))
                check("t", source_t, target["t"][i])

    return {
        "fixture": tag,
        "multiplicities": weights,
        "raw_direction_receipts": receipts,
        "canonical_comparisons": counts,
        "nonzero_canonical_comparisons": nonzero,
        "canonical_total": sum(counts.values()),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this verifier with assertions enabled.")
    print(json.dumps(verify_rank_one(Path(sys.argv[1]), Path(sys.argv[2])), indent=2))
