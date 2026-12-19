"""Certify the rank of the independently checked FIXED52 evaluation rows.

Usage: python fixed52_source_rank_binding.py ARCHIVE.zip SOURCE_INVENTORY.json
"""
import json
import sys
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from fixed52_derivative_aggregation_control import RECON_BLOB, blob, representative, verify
from fixed52_global_reconstruction_control import (
    KINDS, PRIME, altrow, alternate_basis, certificate, det_mod, invariant_basis,
    main as check_frozen_reconstruction, points, row,
)


def checked_matrix_components(archive, fixtures, checked_directions):
    checked = []
    for tag, fixture in fixtures.items():
        diag = list(map(int, tag))
        for a, xa in enumerate(diag):
            target = json.loads(archive.read(f"replay/canonical_{tag}_{a}{a}.json"))
            assert target["diag"] == diag and target["coord"] == [a, a]
            nu = [xa * Fraction(value) for value in target["nu"]]
            t = list(map(Fraction, target["t"]))
            if not xa:
                assert not any(nu) and not any(t)
            else:
                rep = representative(diag, (a, a), compressed=True, include_zero_columns=0 in diag)
                assert rep in fixture["reduced_multiplicities"]
                if rep not in checked_directions[tag]:
                    continue
                source = json.loads(archive.read(f"replay/full_{tag}_{rep}.json"))
                assert nu == [xa*Fraction(value) for value in source["nu"]]
                assert t == list(map(Fraction, source["t"]))
            checked.append((tag, a))
    return checked


def verify_source_rank(archive_path, inventory):
    audit = verify(archive_path)
    frozen = check_frozen_reconstruction(archive_path)
    assert frozen["all_passed"] and frozen["design_count"] == 19
    fixtures = audit["fixtures"]
    assert inventory["reconstruction_blob"] == RECON_BLOB

    static_points = inventory["checked_static_points"]
    aggregate_points = inventory["complete_direction_sets"]
    partial_directions = inventory["checked_partial_directions"]
    assert len(static_points) == len(set(static_points)) and set(static_points) <= fixtures.keys()
    assert len(aggregate_points) == len(set(aggregate_points)) and set(aggregate_points) <= fixtures.keys()
    assert partial_directions.keys() <= fixtures.keys()
    assert not set(aggregate_points) & partial_directions.keys()
    checked = {}
    for tag, fixture in fixtures.items():
        expected = fixture["reduced_multiplicities"].keys()
        directions = expected if tag in aggregate_points else partial_directions.get(tag, [])
        assert len(directions) == len(set(directions)) and set(directions) <= expected
        checked[tag] = set(directions)

    with ZipFile(archive_path) as archive:
        data = archive.read("replay/reconstruction_13fit_2hold.json")
        assert blob(data) == RECON_BLOB
        reconstruction = json.loads(data)
        matrix_rows = checked_matrix_components(archive, fixtures, checked)

    static = [(tag, None) for tag in static_points]
    aggregates = [(tag, None) for tag in aggregate_points]
    table = {}
    for family, (_, _, matrix) in KINDS.items():
        if matrix:
            rows = matrix_rows
        else:
            rows = static if family in ("mass", "y", "v") else aggregates
        table[family] = {}
        degrees = sorted({item["degree"] for item in reconstruction["records"][family] if item["degree"] % 2 == 0})
        for degree in degrees:
            basis = invariant_basis(degree // 2, matrix)
            alternative = alternate_basis(degree // 2, matrix)
            matrices = {
                "invariant": [row(points(tag), axis, basis) for tag, axis in rows],
                "alternative": [altrow(points(tag), axis, alternative) for tag, axis in rows],
            }
            witnesses = {}
            for name, design in matrices.items():
                subset = certificate(design) if len(design) >= len(basis) else None
                assert subset is not None, (family, degree, name)
                assert det_mod([design[i] for i in subset["rows"]]) == subset["det_mod_prime"] != 0
                subset["pivot_labels"] = [rows[i] for i in subset.pop("rows")]
                witnesses[name] = subset
            table[family][degree] = {"columns": len(basis), "rows_checked": len(rows), **witnesses}
    return {
        "scope": "Rank witnesses for the unchanged polynomials on source-checked evaluation rows",
        "reconstruction_blob": RECON_BLOB,
        "archive_sha256": audit["archive_sha256"],
        "prime": PRIME,
        "degrees": table,
        "checked_static_points": static_points,
        "checked_aggregate_points": aggregate_points,
        "checked_matrix_components": matrix_rows,
        "frozen_design_count": frozen["design_count"],
        "frozen_value_comparisons": frozen["value_comparisons"],
        "all_passed": True,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this verifier with assertions enabled.")
    archive, inventory_path = map(Path, sys.argv[1:])
    inventory = json.loads(inventory_path.read_text())
    print(json.dumps(verify_source_rank(archive, inventory), indent=2))
