# The whole mixed sector and its spectrum

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/multiplets-claude-sector-20261229`, baseline `3cffe056f34a5951ec96f1cc7dcbcaab2f9fee9b`. No gate, no workflow, no change of status anywhere.

- **[Report](MIXED_SECTOR_SPECTRUM_2026_12_29.md):** result, examination of the derivation, checks, failed approaches, what is left.
- `lean/`, in order: `TopFunctional`, `TopTuples`, `MixedSector`. Status **L** ([receipt](LOCAL_RECEIPT_2026_12_29.json)).

```sh
python3 research/multiplets-claude-sector-20261229/tools/replay_local.py MATHLIB LEAN_BIN BU_ZIP OUTPUT_DIR --check --controls
```

`BU_ZIP` is artifact 17327040900 of run 50520343201 (1.24 GB); GitHub lists it as expiring on 2027-03-19. With an empty `OUTPUT_DIR` the script compiles 874 donor modules first, more than an hour with two workers.
