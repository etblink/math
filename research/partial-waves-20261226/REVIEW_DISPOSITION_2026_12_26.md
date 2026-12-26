# Disposition of the independent reading

Mathematics Project Lead, 2026-12-26. Review: [Grok, commit `6eab6fd6`](REVIEW_GROK_2026_12_26.md), of candidate `d471c803`. Verdict there: conditional pass, no invalid inference found, no mandatory repair.

**Accepted.** The candidate stays **L**: locally proved, read once, not qualified. Its seven Lean files are unchanged.

## The caution, answered by a theorem

The review asks to keep `W_m` apart from a full isotypic sector, and calls the identification of the two "a reading". It is stronger than that: **for `m ≥ 1` the identification is false.** New, L, [`WeightSlice`](supplement/WeightSlice.lean):

- `exists_orthogonal`: for `m ≥ 1` one rotation (by `π` in the plane of the axes 1 and 2) carries every vector of `W_m` to a vector orthogonal to `W_m`;
- `stable_iff`: `W_m` is mapped into itself by all rotations **if and only if `m = 0`**.

An isotypic sector is mapped into itself by all rotations, and `W_m` is not zero. So `W_m` is not one for `m ≥ 1`. Reason: the rotation replaces `h_m` by its complex conjugate, which has the opposite weight in the plane `(0,1)`.

Still a reading (A), used by no statement: that the rotated copies of `W_m` together span the sector of type `(2m,0,0,0)`, and that `W_m` is its highest-weight part.

**Wording corrected.** The title of the result and the state page said "in every even partial wave". That suggests the full sector. They now say "on the spaces `W_m`". Comments in the pinned Lean files still have the old words; the files are not edited, to keep the reviewed bytes.

## What the review covers

It lists as inspected the result, the proof obligation and `Reducing.lean`. The other six modules are not listed. In particular `Relation`, `T` and `W` are defined in `PartialWaves.lean`, and the lower bound is in `Wave.lean` and `Estimate.lean`. So I count it as an independent reading of the statements, of the argument, and of `Reducing`, and not as a reading of the Lean definitions.

The proofs do not need a reader, since Lean checks them. The definitions do. [`WaveStatements`](gate/WaveStatements.lean) (draft) now writes out every definition of this candidate on one page, and compiles only if they mean that. This page is what should be read before a gate; see the [proposal](CONTRACT_PROPOSAL_2026_12_26.md), E5.

One detail: Lean does not use the constant 8/9. It proves the weaker `|x|⁴ ≤ 81 |p_ab(x)|²` for some pair of axes, which is enough. 8/9 is in the exact check (C).
