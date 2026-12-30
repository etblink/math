# Triangle decomposition, pure-seed moments and parity identities

2026-12-30. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/zero-modes-claude-triangle-20261230`, baseline `e1fadc3892cc93bf84995b663ea5e74ed3b61565`. No gate, no workflow, no change of status anywhere.

- **[Report](TRIANGLE_MOMENTS_AND_PARITY_2026_12_30.md):** results, review of the triangle note, cost, failed approaches, what is open.
- `lean/`, status **L** ([receipt](LOCAL_RECEIPT_2026_12_30.json)), in order:
  - triangles: `PackedColumns`, `TriangleGauge`, `TensorTree`, `TreeRecords`;
  - seed: `TriangleData` (generated), `SeedTensor`, `SeedCompare`;
  - moments: `PointPowers`, `InvariantPowers`, `PointsSix`, `SeedMoments`, `SixthMoment`, `PointsHighA`, `PointsHighB`, `PointsHighC`, `HigherMoments` (generated);
  - records: `PureRecords`;
  - parity: `SectionParity`, `BetaParity`, `ParityRecords`.
- [`checks/triangle_gauge.py`](checks/triangle_gauge.py), [output](checks/triangle_gauge.json): exact check of the local operator (C).

```sh
cd research/zero-modes-claude-triangle-20261230
python3 -I tools/replay_local.py MATHLIB LEAN_BIN BU_ZIP OUTPUT_DIR --check --controls
python3 tools/gen_triangle_data.py      # rewrites lean/TriangleData.lean
python3 tools/gen_higher_moments.py     # rewrites lean/HigherMoments.lean
python3 checks/triangle_gauge.py
```

`BU_ZIP` is artifact 17327040900 of run 50520343201 (1.24 GB); GitHub lists it as expiring on 2027-03-19.
