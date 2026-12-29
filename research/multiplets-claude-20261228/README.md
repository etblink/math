# Mixed-type trial function: rotation law, norm bound, highest weight

2026-12-28. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/multiplets-claude-covariance-20261228`, baseline `25d09997b8ea4c7951c56e9120be12c0cf8e2547`. No gate, no workflow, no change of status anywhere.

- **[Report](MIXED_TYPE_COVARIANCE_2026_12_28.md):** conclusions, derivations, source correspondence, what is left.
- `lean/`: five modules, **L** (local strict compile, stock `leanchecker`, standard axioms; [receipt](LOCAL_RECEIPT_2026_12_28.json)). Order: `MixedAlgebra`, `MixedWeights`, `MixedVectors` (abstract), `MixedType`, `MixedTypeCore` (original core).
- `checks/`: exact arithmetic (**C**), with the recorded outputs.

```sh
G=lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean        # from the repository root
python3 -I research/multiplets-claude-20261228/checks/mixed_type_covariance.py $G   # standard library only, about 7 minutes
python3 -I research/multiplets-claude-20261228/checks/sphere_average.py
python3 research/multiplets-claude-20261228/tools/replay_local.py MATHLIB LEAN_BIN EMPTY_DIR --check   # 230 donors + 5 modules, about 35 minutes on 2 cores
```
