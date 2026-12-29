# The direct Hamiltonian residual for the mixed-type vectors

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/multiplets-claude-residual-20261229`, baseline `a598910fd2b841b5e078490b0f53a2e24de68c16`. No gate, no workflow, no change of status anywhere.

- **[Report](DIRECT_RESIDUAL_2026_12_29.md):** result, examination of the derivation, checks, failed approaches, what is left.
- `lean/`, in order: `Homogeneous`, `ShellResidual`, `FieldCommutator`, `MixedFamily`, `MixedResidual`. Status **L** ([receipt](LOCAL_RECEIPT_2026_12_29.json)).

```sh
python3 research/multiplets-claude-residual-20261229/tools/replay_local.py MATHLIB LEAN_BIN BU_ZIP OUTPUT_DIR --check --controls
```

`BU_ZIP` is artifact 17327040900 of run 50520343201 (1.24 GB); GitHub lists it as expiring on 2027-03-19. With an empty `OUTPUT_DIR` the script compiles 804 donor modules first, about an hour with two workers.
