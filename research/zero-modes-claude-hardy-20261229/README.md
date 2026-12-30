# The projected Hardy estimate and the `47/20` existence criterion

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/zero-modes-claude-hardy-20261229`, baseline `1a6986c3a509ed12a0959239e427468d0595e8ca`. No gate, no workflow, no change of status anywhere.

- **[Report](PROJECTED_HARDY_LEAN_2026_12_29.md):** result, assessment of the proposal, checks, failed approaches, what is left.
- `lean/`, in order: `GroupedPairing`, `ChargeProjectors`, `ProjectedNorms`, `ProjectedHardy`, `ProjectedEndpoint`, and separately `ProjectedFixed52`. Status **L** ([receipt](LOCAL_RECEIPT_2026_12_29.json)).
- [`checks/refinement.py`](checks/refinement.py), [output](checks/refinement_2026_12_29.json): status **C**.

```sh
python3 research/zero-modes-claude-hardy-20261229/tools/replay_local.py MATHLIB LEAN_BIN BU_ZIP OUTPUT_DIR --check --controls
python3 -I research/zero-modes-claude-hardy-20261229/checks/refinement.py .
```

`BU_ZIP` is artifact 17327040900 of run 50520343201 (1.24 GB); GitHub lists it as expiring on 2027-03-19. The script needs it. Only `ProjectedFixed52` imports modules that have no source in the checkout.
