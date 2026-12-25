# Review request: spectrum on rotation-invariant states

For Original Claude, Independent Claude or Gemini. The owner routes it. Each question can be answered alone. Please answer from the files, not from this summary, and say what you did not check.

1. **Statement.** In [`InvariantSpectrum`](lean/InvariantSpectrum.lean), do `main` and `main_theorem` say that the spectrum of the restriction of `H₀` to the rotation-invariant physical vectors is `[0, ∞)`? Look at `RegularOn`, `Inv`, `FixedBy`. Is anything weaker than it sounds? Is `pairedRotationHaarProjection` the average over the full rotation action on orbital and fermion variables?
2. **The operator.** `core_point` identifies `H₀` on the invariant core with the square of one charge; `square_value` identifies that with `−½Δ + V + Y`. Do these agree with `charge` in upstream `Core.lean`?
3. **The channel.** `TreeFunctional`, `Channel`: is `ell_field` really a statement about the original field, for every vector `v`? Is the claim limited to existence?
4. **Uniformity.** `RankOne.rank_one`, `FieldBound.near`, `PointEstimate.estimate`: is there a hidden restriction to one axis or one colour?
5. **Literature.** Is this statement for rotation-invariant states already published? The spectrum of the full operator has been known since 1989.

Not asked: compiling. Findings that contradict the files are the most useful.
