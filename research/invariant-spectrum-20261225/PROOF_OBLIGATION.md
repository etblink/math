# Proof obligation and acceptance contract: spectrum on rotation-invariant states

Mathematics Project Lead, 2026-12-25. Authorised by the owner on 2026-12-24 with six constraints, which this file implements. **No gate, workflow or qualifier exists for this target.** All obligations below are now met locally (L); see the [result](RESULT_2026_12_25.md) for what is still missing before a gate.

> **Amended on 2026-12-26 with the owner's approval** (A1 to A6 of the [amendment](CONTRACT_AMENDMENT_PROPOSAL_2026_12_26.md)). The text below is the original contract, unchanged. The combined contract that the gate implements is [RIS1](RIS1_CONTRACT_2026_12_26.md); it is [GREEN](RIS1_GREEN_2026_12_26.md).

## The statement to be proved

`H₀ = originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData`; `Inv` is the space of `Ψ` in the physical space fixed by `pairedRotationHaarProjection`, the rotation average used in CLA5.

> **Main (M1).** For every real `E ≥ 0` and `ε > 0` there is `Ψ ∈ dom H₀`, `Ψ ∈ Inv`, `‖Ψ‖ = 1`, `‖H₀Ψ − EΨ‖ < ε`.
>
> **Equivalence (M2).** For real `E`: `H₀ − E` is bounded below by a positive constant on `dom H₀ ∩ Inv` and maps it onto `Inv`, if and only if `E < 0`.

No hypotheses may remain. M2 follows from M1, `H₀ ≥ 0`, self-adjointness, and the fact that the average commutes with `H₀`.

**The hypothesis about the channel** is obligation S3. It is a statement to be proved, `p(Y)s ≠ 0` at one rank-one point. It is not an assumption of M1. That there is *only* one channel is neither claimed nor needed.

## Obligations

| | Statement | Status | Where |
|---|---|---|---|
| S1 | on gauge-invariant core functions `H f = −½Δf + V f + Y f`, `Y` linear in `x`, with an explicit formula | **L**, for each single charge; compared with an independent exact expansion (C) | [`PointwiseHamiltonian`](lean/PointwiseHamiltonian.lean), [`CoreHamiltonian`](lean/CoreHamiltonian.lean) |
| S2 | levels of a sum of commuting operators; the filter `p`; explicit defect and Lipschitz bounds | **L**, also for the original `Y` at the anchor | [`Levels`](lean/Levels.lean), [`FilterBound`](lean/FilterBound.lean), [`PairLevels`](lean/PairLevels.lean), [`AnchorLevels`](lean/AnchorLevels.lean) |
| S3 | **the channel exists**: the seed has a nonzero component on the lowest level at `e_(8,0)` | **L**: `p(Y)s ≠ 0` for the original `Y` and every `p` with `p(−8√2) ≠ 0` | [`SeedSum`](lean/SeedSum.lean), [`TreeFunctional`](lean/TreeFunctional.lean), [`Channel`](lean/Channel.lean) |
| S4 | covariance of `Y` and `s`; hence levels and `z₀` are the same at every rank-one point | **L**: `rank_one_point`, every unit `n`, `q` | [`FieldPowers`](lean/FieldPowers.lean), [`Transport`](lean/Transport.lean), [`AnchorLevels`](lean/AnchorLevels.lean) |
| S5 | distance to rank one `≤ 6√V/r²`, in space and colour together | **L** | [`RankOne`](lean/RankOne.lean) |
| S6 | the scalar identities of section 3 and the derivatives of `G` | **L**, exact at every `x`, including `0 ≤ det M ≤ V²/(3r²)` and the cancellation of `8√2 r` | [`LineCalc`](lean/LineCalc.lean), [`PotentialCalc`](lean/PotentialCalc.lean), [`PhaseCalc`](lean/PhaseCalc.lean) |
| S7 | `‖Z‖`, `‖∇Z‖`, `‖ΔZ‖` bounded by explicit constants over `1, r, r²` | **L**, `near` and `filtered_calc`; cruder constants than PROOF | [`FieldBound`](lean/FieldBound.lean), [`FilterCalc`](lean/FilterCalc.lean) |
| S8 | the pointwise estimate of section 4 with explicit `K` | **L**, `estimate`, `H_bound`: every `x` with `‖x‖ ≥ L/2`, constant `Q` | [`PointEstimate`](lean/PointEstimate.lean), [`Trial`](lean/Trial.lean) |
| S9 | moments, lower bound and good shells | **L**, applied to `G`: `good_shell`, `upper`, `lower` | [`ShellMass`](lean/ShellMass.lean), [`Exponent`](lean/Exponent.lean) |
| S10 | `f` is in the gauge-invariant core and rotation invariant | **L**: `Ψ_gauge`, `Ψ_plane`, `average_core_of_planes` | [`Invariance`](lean/Invariance.lean) |
| S11 | assembly to M1 and M2 | **L**: `InvariantSpectrum.main`, `InvariantSpectrum.main_theorem`, no hypotheses | [`InvariantSpectrum`](lean/InvariantSpectrum.lean) |

Section numbers refer to [PROOF](PROOF.md).

## Rules for the bounds

- The estimate S8 must be a pointwise inequality for all `x`, with a constant given by a formula in `k`, the cut-off and the constants of S7. Constants obtained only from compactness are allowed for the cut-off function, not for the dependence on `x` in space or colour.
- No bound may be asserted only near one axis or one colour direction.
- `L` must be produced by the proof, from S9. No unquantified "for large `L`".

## Acceptance contract (draft, for the owner)

A gate may be prepared only when all of the following hold.

1. S1 to S11 are **L**: strict compile, stock `leanchecker` replay, axioms exactly `propext`, `Classical.choice`, `Quot.sound`, no `sorry`, no `native_decide`.
2. M1 and M2 have the form above, checked against the upstream definitions, with no hypotheses.
3. The analytical proof has been read once more against the Lean statements, and differences are recorded.
4. CLA1 to CLA7 modules are imported unchanged, pinned by blob. Their receipts and statements are not edited. The new result is a separate record.
5. At least three controls fail at a mathematical step. Planned: `E ≤ 0` for `E < 0` in M2; a wrong coefficient in `G`, so that the zero-point energy does not cancel; a filter that keeps a level other than the lowest.
6. The contract lists what GREEN would not give: existence or uniqueness of a zero-energy state, uniqueness of the channel, absolute continuity, SU(N) for `N > 2`, physical claims.
7. Full local rehearsal of all modes.

## Separation of evidence

- Qualified results: only in receipts of CLA1 to CLA7 and earlier. Nothing in this folder is qualified.
- Numerical and finite experiments: [`experiments/`](experiments/README.md).
- Approaches dropped, with reasons: [FAILED_APPROACHES](FAILED_APPROACHES.md).
