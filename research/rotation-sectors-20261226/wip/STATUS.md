# Work in progress: D3

2026-12-26, checkpoint so that a restart loses nothing. **Nothing here is a result yet.**

| File | State |
|---|---|
| [`HalfTurnPhase`](../lean/HalfTurnPhase.lean), [`GaugeHalfTurn`](../lean/GaugeHalfTurn.lean) | compile strictly, standard axioms; replay pending. The original gauge half-turn equals `half`, with no open sign |
| [`HalfTurnFlow`](../lean/HalfTurnFlow.lean) | same. The turn by `π` on functions; a skew field does not change a Gaussian average |
| [`SliceTurn`](../lean/SliceTurn.lean) | same. Action of rotations and of the combined half-turn on the slice |
| [`OddAverage`](../lean/OddAverage.lean) | same. The component in the lowest level vanishes for a function of odd type, abstract carrier |
| [`CoreGenerator`](../lean/CoreGenerator.lean), [`OddComponent`](../lean/OddComponent.lean) | same. Binding to the original core; the whole generated module; **D3 closed for direction 8** (`odd_module`, `odd_slice`) |
| [`ModuleAction`](../lean/ModuleAction.lean), [`PlaneCovariance`](../lean/PlaneCovariance.lean) | same. D7: stable modules are kept by the group; the energy density is covariant |
| [`AllDirections`](../lean/AllDirections.lean), [`OddBound`](../lean/OddBound.lean) | same. **D3 and D7 together** (`odd_bound`) for a coordinate colour axis |

Next: replay and controls; assessment of the handoff; record.

The [handoff](../reviews/odd_ell_handoff.md) and its [checks](../reviews/odd_ell_checks.py) are an independent reviewer's suggestions, forwarded by the owner. The assessment follows. Scripts in [`tools`](../tools) use paths of the working container.
