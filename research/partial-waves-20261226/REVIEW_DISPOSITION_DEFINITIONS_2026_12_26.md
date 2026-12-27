# Disposition of the reading of the definitions

Mathematics Project Lead, 2026-12-26. Reading: [Grok, commit `c769ed10`](REVIEW_DEFINITIONS_GROK_2026_12_26.md), of `WaveStatements` and `WeightSlice` at the blobs tested in [run 52016781890](EPW1_RUN_2026_12_26.md). Verdict there: **PASS WITH REMARKS.** No statement says something other than claimed. No repair required.

**Accepted.** It covers both files that E5 names and answers both questions of E5 with yes.

## The one remark, settled

The reading left open whether the coordinates in `turned` are turned the same way as by `pairedRotationAction`, because the file that defines the action was not opened. **They are.** New, L, outside the gate: [`Convention.action_ae`](supplement/Convention.lean). For every rotation `g` and every state `v`, the value of `pairedRotationAction g v` at `x` is, for almost every `x`, the fermion factor of `g` applied to `v` at the point with coordinates `turned g x k C`. `value_eq`: `value m g x` is `h_m` at the same point. With the index order reversed the file does not compile.

By hand: `orbitalMatrix A` is block-diagonal with blocks `Aᵀ`, and the action composes with it, so the coordinate `(k,C)` becomes `Σ_l A_{lk} x_{lC}`. This is `turned`.

## Where I disagree

The reading says that with different conventions the definition of `W_m` "would still be the intended one". It would not (A). Turning functions by `g⁻¹` where states are turned by `g` makes the relations a right ideal of the group algebra instead of a left one. The common kernel is then stable under all rotations, and only the zero vector is left when `h_m` spans an irreducible space of dimension above 1, that is for `m ≥ 1`. So `exists_ne_zero` already excluded a mismatch. The question was worth asking, and it is answered.

## Scope of the reading

Opened: the two files, the contract and `PartialWaves`. Not opened: `Wave`, `Rotated`, `EvenWaves`, `ReducedSpectrum` and the three files of the action. For S1 to S7 this is enough: `WaveStatements` restates `W_m`, the domain, the action and the inverse in terms of `H₀` and `pairedRotationAction`, and Lean checks that the restatements hold. Both are the objects of RIS1.

## What remains

The reading came after the run. E5 says "before dispatch". Accepting it is a change of the contract. **The owner approved it on 2026-12-26;** the result is [Q](EPW1_GREEN_2026_12_26.md).
