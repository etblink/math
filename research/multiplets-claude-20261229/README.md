# The transverse Gram identity and the norm of the mixed-type multiplier at rank one

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/multiplets-claude-anchor-gram-20261229`, baseline `ed0f426af266fe127d143058d879bbbb7322741f`. No gate, no workflow, no change of status anywhere.

- **[Report](ANCHOR_GRAM_IDENTITY_2026_12_29.md):** results, proof, missing imports, a correction to the previous report, what is left.
- `lean/`: nine modules, **L** ([receipt](LOCAL_RECEIPT_2026_12_29.json)). Order: `GramAlgebra`, `GramHilbert`, `GramAnchor`, `GramPolar`, `GammaFrame`, `MixedAnchor`, `MixedAnchorSeed`, `MixedTransport`, `MixedCover`. The first six need no archived build.
- `checks/`: exact arithmetic, **C**, with the recorded output.

```sh
G=lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean            # from the repository root
python3 -B research/multiplets-claude-20261229/checks/small_fock_gram.py $G           # NumPy, a few seconds
python3 research/multiplets-claude-20261229/tools/replay_local.py MATHLIB LEAN_BIN BU_ZIP EMPTY_DIR --check --controls
```

`BU_ZIP` is artifact 17327040900 of run 50520343201 (1.24 GB); GitHub lists it as expiring on 2027-03-19.
