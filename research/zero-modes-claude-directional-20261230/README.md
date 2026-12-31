# The `ν`, `t` and `v` premises of the original O5 consumer

2026-12-30. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/zero-modes-claude-directional-20261230`, baseline `311e2f5ecc1676b0a037dcc2af6559e3a76a19eb`. No gate, no workflow, no change of status anywhere.

- **[Report](DIRECTIONAL_SOURCES_2026_12_30.md):** results, review of the reductions, cost, failed approaches, what is open.
- `lean/`, status **L** ([receipt](LOCAL_RECEIPT_2026_12_30.json)), in order:
  - `β`, right degree one: `BetaRight`;
  - consumer as colour fields: `MatField`, `GramField`, `PairCov`, `ConsumerNT`, `Uniq`;
  - product rule, Euler identity, Ward decomposition: `LineRule`, `WardDiag`;
  - derivative and commutator arrays: `DirArrays`, `DirEval`;
  - `v` operator: `PotOp`, `PotDiag`, `PotCore`, `Occ`, `PotNum`;
  - core tables: `DirTables` (data), `CoreTools`, `WeightTables`, thirteen files `Dir***`, `CoreNu`, `CoreT`, `CoreV`;
  - sections and premises: `SecTables`, `SecCompare`, `SecAgreeN`, `SecAgreeT`, `SecAgreeV`, `ConsumerNTV`, `ConsumerLeft`.
- `tools/`: exact integer model and the generators. `checks/directional_values.json`: the integer pairings (C).

```sh
cd research/zero-modes-claude-directional-20261230
python3 -I tools/replay_local.py MATHLIB LEAN_BIN BU_ZIP OUTPUT_DIR --check --controls     # two workers, up to 5 GB each
python3 -I tools/dir_values.py          # recomputes checks/directional_values.json
python3 -I tools/gen_tables.py          # refits the tables and compares them with lean/DirTables.lean
python3 -I tools/gen_points.py OUT; python3 -I tools/gen_pairs.py OUT      # rewrites the generated files into OUT (default: lean/)
```

`BU_ZIP` is artifact 17327040900 of run 50520343201 (1.24 GB); GitHub lists it as expiring on 2027-03-19.
