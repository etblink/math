# Supplement: from the two theorems to the spectrum

Adopted 2026-12-26 by the Mathematics Project Lead. **Q since 2026-12-26: [RIS1 GREEN](../RIS1_GREEN_2026_12_26.md).** Part of the [gate contract](../RIS1_CONTRACT_2026_12_26.md) by the [amendment](../CONTRACT_AMENDMENT_PROPOSAL_2026_12_26.md) the owner approved.

**Origin.** Written by the RWE project's Original Claude while reviewing the candidate; source: `etblink/relational-world-engine`, commit `8711e641f6b1de85faf6696b5a8accbf9dbfc2ef`, `records/invariant-spectrum-response-claude/`. `ThirtySixPlanes` was added here.

| Module | Proves | Blob here | Change |
|---|---|---|---|
| `ReducedSpectrum` | restriction of a self-adjoint operator to a commuting projection is self-adjoint; `RegularOn` is the resolvent set; non-real numbers are in it | `1a26c029` | none |
| `QuarterTurn` | a quarter turn carries one plane to another; quadratics in Clifford generators close without a constant | `ab9b6f5f` | none |
| `Onto` | rotations in the planes through one axis generate SO(n) | `1a386761` | none |
| `FermionAlgebra` | the so(9) relations for the project's own spin and fermion generators | `6a51d931` | none |
| `FullRotations` | all 36 planes, all angles, in one group; restriction of `H₀` self-adjoint | `cfb2df3b` | none |
| `WholeSpectrum` | **the spectrum is `[0, ∞)`**; wrong range and wrong level refuted | `e38cf2da` | one sentence of the header: it no longer uses a stand-in. Was `19b9d613` |
| `ControlColour`, `ControlPhase` | fixed colour direction and wrong zero-point coefficient refuted | `52517a05`, `52a86866` | none |
| `ThirtySixPlanes` | invariant under the average = invariant under all 36 plane rotations | `3529159a` | new |

`ControlLevel` was built too and passes. It is left out because `WholeSpectrum.wrong_level_is_false` says the same about the original field.

## Reading by the Project Lead

I read all proofs of these files against the definitions of the project. I wrote the candidate but not the supplement. I found no error.

- `InResolventSet` is the usual definition: an everywhere defined, bounded, two-sided inverse. `spectrumSet` is its complement in `ℂ`.
- `Hinv` is `H₀` with domain `dom H₀ ∩ Inv`, as an operator in the space of invariant physical vectors. The hypotheses used about the average (idempotent, residual orthogonal, commutes with `H₀`, keeps the physical space) are the qualified statements of G18HBD33.
- `spectrum_eq` cannot hold for an empty space: the spectrum would then be empty.
- The conjugation by a quarter turn gives the third plane in all three parts with the same sign. No integration of a Lie algebra is used.

This is not an independent review in the full sense: both authors and I are the same model family. [Grok](../INDEPENDENT_REVIEW_SUPPLEMENT_2026_12_26.md) read the files independently and found no invalid step.
