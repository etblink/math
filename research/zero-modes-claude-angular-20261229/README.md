# The rank-three angular Hardy estimate and the `7/3` existence criterion

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/zero-modes-claude-angular-20261229`, baseline `f7187e8fdf19c1dea65e3c835f19b2e83a6a71b8`. No gate, no workflow, no change of status anywhere.

- **[Report](ANGULAR_HARDY_LEAN_2026_12_29.md):** result, examination of Section 4, a sharper constant (A+C), checks, failed approaches, what is left.
- `lean/`, in order: `AngularScalar`, `AxisAverage`, `AngularHardy`, `AngularEndpoint`. Status **L** ([receipt](LOCAL_RECEIPT_2026_12_29.json)).
- [`checks/pointwise.py`](checks/pointwise.py), [output](checks/pointwise_2026_12_29.json): exact and floating checks, labelled in the script. [`checks/majorants.py`](checks/majorants.py), [output](checks/majorants_2026_12_29.json): averages of the polynomial majorants, floating point.

```sh
python3 research/zero-modes-claude-angular-20261229/tools/replay_local.py MATHLIB LEAN_BIN BU_ZIP OUTPUT_DIR --check --controls
python3 research/zero-modes-claude-angular-20261229/checks/pointwise.py .
python3 research/zero-modes-claude-angular-20261229/checks/majorants.py
```

`BU_ZIP` is artifact 17327040900 of run 50520343201 (1.24 GB); GitHub lists it as expiring on 2027-03-19. The script needs it; the Lean files import no module without source.
