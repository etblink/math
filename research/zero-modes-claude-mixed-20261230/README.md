# `Φ` and `H₃` on the triangle sectors, all mass and Yukawa records

2026-12-30. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/zero-modes-claude-mixed-20261230`, baseline `2a7688e9ad615fd40a7dbc87e70f294347f556eb`. No gate, no workflow, no change of status anywhere.

- **[Report](MIXED_CORES_AND_RECORDS_2026_12_30.md):** results, review of the source reductions, cost, failed approaches, what is open.
- `lean/`, status **L** ([receipt](LOCAL_RECEIPT_2026_12_30.json)), in order:
  - arrays: `DigitArrays`, `DigitDots`, `DigitGroups`, `BlockColumns`, `BlockPairs`, `BlockArrays`, `BlockOps`, `ArrayEval`, `ArrayExpr`, `VectorExpr`;
  - seed: `SeedArrays`, `SeedData`, `SeedTotal`;
  - `Φ`: `PhiSource`;
  - `H₃`: `H3Algebra`, `H3Source`, `RowSwap`, `Traceless`, `LeftG`, `LeftU`, `LeftB`, `LeftSum`;
  - records: `CorePoly`, `CoreShape`, `CoreValue`, `PointEval`, ten files `Point***`, `MixedMoments`, `MixedRecords`;
  - joint certificate: `SourceWords`, `JointCore`, `JPhi***`, `JH3***`, `JointForm`.
- `tools/`: `blocks.py` (exact integer model) and the generators. `gen_block_tables.py` and `gen_source_words.py` only compare; the others rewrite their files.
- `checks/`: [`joint_tensors.py`](checks/joint_tensors.py) compares the proved tensors with the Lead's digests ([output](checks/joint_tensors.json)); [`mixed_polynomials.json`](checks/mixed_polynomials.json) lists the 34 polynomials (C).

```sh
cd research/zero-modes-claude-mixed-20261230
python3 -I tools/replay_local.py MATHLIB LEAN_BIN BU_ZIP OUTPUT_DIR --check --controls     # needs 12 GB of free memory
python3 tools/gram_values.py            # then gen_points.py, gen_mixed_moments.py
python3 tools/gen_left_vectors.py
python3 tools/gen_joint_fields.py
LEAN_PATH=... lean checks/ExportTensors.lean > tensors.txt && python3 checks/joint_tensors.py tensors.txt
```

`BU_ZIP` is artifact 17327040900 of run 50520343201 (1.24 GB); GitHub lists it as expiring on 2027-03-19.
