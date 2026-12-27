# Work in progress: D3

2026-12-26, checkpoint so that a restart loses nothing. **Nothing here is a result yet.**

| File | State |
|---|---|
| [`HalfTurnPhase`](../lean/HalfTurnPhase.lean), [`GaugeHalfTurn`](../lean/GaugeHalfTurn.lean) | compile strictly, standard axioms; replay pending. The original gauge half-turn equals `half`, with no open sign |
| [`HalfTurnFlow`](../lean/HalfTurnFlow.lean) | same. The turn by `π` on functions; a skew field does not change a Gaussian average |
| [`SliceTurn`](../lean/SliceTurn.lean) | same. Action of rotations and of the combined half-turn on the slice |
| [`OddAverage`](OddAverage.lean.txt) | **draft with errors.** The component vanishes for odd type, abstract carrier |

Next: finish `OddAverage`; bind to `rotation_apply` (CoreEstimate) and the gauge action; extend by `generated_eq`; then D7 by transport.

The [handoff](../reviews/odd_ell_handoff.md) and its [checks](../reviews/odd_ell_checks.py) are an independent reviewer's suggestions, forwarded by the owner. The assessment follows. Scripts in [`tools`](../tools) use paths of the working container.
