# Work in progress: D5 and D6

Checkpoint file, so that a restart loses nothing. D3 and D7 are finished ([record](../ODD_BOUND_2026_12_26.md)).

| File | State |
|---|---|
| [`GaugeCut`](../lean/GaugeCut.lean) | compiles strictly, standard axioms; replay pending. Colour transport. **The lemma called missing in the [assessment](../reviews/ASSESSMENT_ODD_HANDOFF_2026_12_26.md) is not needed**: for gauge-invariant `f` only the cut-off moves |
| [`ExtraCut`](../lean/ExtraCut.lean) | same. The finite partition with one extra cut-off |
| [`OddClass`](../lean/OddClass.lean) | same. **D5: `odd_class_bound`**, `c∫|x||f|² ≤ q(f) + C∫|f|²` for odd types |

Next: D6, from the bound to the spectrum, along CLA3 and CLA4.

Scripts in [`tools`](../tools) use paths of the working container.
