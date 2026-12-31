# The `τ` and `β` premises, and the composition with the original consumer

2026-12-31. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/zero-modes-claude-angular-20261230`, baseline `7b89871adbce2a7a63c8594d37446a5f41732f3f`. Local candidates: no gate, no workflow, no change of status anywhere.

- **[Report](ANGULAR_FAMILIES_AND_COMPOSITION_2026_12_31.md):** results, benchmark, cost, failed approaches, what to review.
- `lean/`, status **L** ([receipt](LOCAL_RECEIPT_2026_12_31.json)), in order:
  - gauged Majorana operators on the four blocks: `Modes`, `PackOps`, `BlockForm`;
  - one spare row, two occupation levels: `TwoTab` (generated), `TwoCol`, `TwoArr`, `TwoSum`, `TwoEval`, `TwoDot`; benchmark `Bench123`;
  - bilinears inside the blocks: `OneTab` (generated), `OneCol`;
  - symmetries and reduction to lists: `GenAct`, `Forms`, `FormSym`, `PointForm`;
  - polynomials and tables: `HomPoly`, `TauBeta`, `PhiDer`, `ItemNum`, `KTab` (generated), `KOps`, `AngTables` (generated);
  - ten integer points: 73 generated files `Ang<point><part>`; `CoreTB` (generated);
  - sections: `SecTB`, `SecEnd`, `SecAg**` and `SecAgreeTB` (generated);
  - **`O5Angular`** (the two families), **`Fixed52End`** (the composition).
- `tools/`: exact integer model, generators, replay. `checks/core_tables.json`: the core tables (C). `checks/compile_costs.json`: measured cost.

```sh
cd research/zero-modes-claude-angular-20261230
python3 -I tools/replay_local.py MATHLIB LEAN_BIN BU_ZIP OUTPUT_DIR --check --controls     # several hours, two workers, 16 GB
python3 -I tools/replay_local.py MATHLIB LEAN_BIN BU_ZIP OUTPUT_DIR --check --controls --reuse --minutes=110     # in segments
python3 tools/gen_angular.py OUT; python3 tools/gen_core.py OUT; python3 tools/gen_agree.py OUT      # 92 generated files, seconds
python3 tools/gen_ktab.py; python3 tools/gen_tables.py          # rewrite lean/KTab, TwoTab, OneTab; they read ang_core.py and the two previous directories
```

`BU_ZIP` is artifact 17327040900 of run 50520343201 (1.24 GB); GitHub lists it as expiring on 2027-03-19.
