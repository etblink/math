# Proposed contract SEC1

Mathematics Project Lead, 2026-12-27. **Approved by the owner on 2026-12-27, F1 to F5, at commit `d0326a2a3dd5189d0003c7f34f2c1b81abb5e6eb`.** Implemented in the [SEC1 contract](SEC1_CONTRACT_2026_12_27.md). The text below is the proposal as approved. It follows the [ODS1 contract](ODS1_CONTRACT_2026_12_26.md); only what differs is explained.

## F1. Statements

All for every natural number `ℓ`, `m`, or odd `n`, without hypotheses. Written out in [`SectorStatements`](lean/SectorStatements.lean).

| | Statement |
|---|---|
| S1 | a gauge-invariant core function `p ≠ 0` with the highest-weight equations of `(ℓ,0,0,0)` that generates a finite-dimensional module exists |
| S2 | the rotated copies of `p` span a finite-dimensional irreducible representation |
| S3 | `K_ℓ` is the closed span of all rotation-stable subspaces of `P₀` isomorphic to it |
| S4 | `K_ℓ` contains every state that satisfies the equations weakly |
| S5 | `K_ℓ ⟂ K_ℓ'` for `ℓ ≠ ℓ'` |
| S6a–c | `ℓ = 2m`: `K_ℓ` reduces `H₀`; the part is self-adjoint; **its spectrum, as a set, is `[0, ∞)`** |
| S7a–d | `ℓ = n` odd: `K_ℓ` reduces `H₀`; the part is self-adjoint; **its spectrum is the set of its eigenvalues: infinite, finite below any bound, all at least some `ε > 0`**; finite multiplicities, eigenvectors span a dense subspace |

**Title:** "On the rotation sector of type `(ℓ,0,0,0)` the spectrum of the relative SU(2) BFSS Hamiltonian is the set `[0, ∞)` for even `ℓ`, and purely discrete and positive for odd `ℓ`; these sectors are mutually orthogonal."

"Sector" means the isotypic component by S2 and S3. That the irreducible representation with such a vector is the one labelled `(ℓ,0,0,0)` is the theorem of the highest weight (A).

## F2. What is built

168 modules, one job.

| Part | Modules | Pinned by |
|---|---|---|
| Also in ODS1 | 148 | the blob in the ODS1 qualifier |
| Also in EPW1 | 3 (`ThirtySixPlanes`, `EvenWaves`, `WeightSlice`) | the blob in the EPW1 qualifier |
| New | 17: `RotationSector`, `TurnDerivative`, the twelve of the [even result](RESULT_EVEN_COMPLETE_2026_12_27.md), `SectorAlgebra`, `Sector`, `SectorStatements` | blob; equal to the approved commit |

No new donors in `lean/`. Axioms, forbidden words, strict flags: as in ODS1.

## F3. Replay

As in ODS1, with the stored ODS1 receipt (run 52081288842) as a further source. The 17 new modules are always replayed. For up to 151 modules the replay evidence is that of the earlier runs.

## F4. Independent reading

- Done: Grok, on the first version of the statements ([answer](reviews/REVIEW_GROK_SECTOR_2026_12_27.md), [assessment](reviews/ASSESSMENT_GROK_SECTOR_2026_12_27.md)). One gap, fixed.
- **Required before dispatch:** someone who did not write it reads the changed part, S6a to S7d with `spectrum_iff`, `part_iff` and `isEigen_iff`, and says whether they state the title.

## F5. Controls

Each changes one statement in a copy, which must fail with exactly one error at the mismatch. All were tried locally.

| Control | Change |
|---|---|
| `even_without_zero` | `(0, ∞)` for `[0, ∞)` in S6c |
| `finitely_many_odd_levels` | "finite" for "infinite" in S7c |
| `same_weight_orthogonal` | orthogonality without `ℓ ≠ ℓ'` |
| `irreducible_without_nonzero` | irreducibility without `U ≠ 0` |

## What GREEN would not give

- continuous or absolutely continuous spectrum, absence of eigenvalues in `[0, ∞)`, the number of channels; a gap of `H₀`; a value for `ε`;
- zero-energy states, other types, the multiplet label `R`;
- the essential spectrum (A, a corollary); novelty: [arXiv:2611.31649](https://arxiv.org/abs/2611.31649) would imply part of it, if correct;
- `SU(N)` for `N > 2`, the centre of mass, physical validity.

RIS1, EPW1 and ODS1 stay independent results.

## Cost

ODS1 took 125 minutes for 148 modules with 34 replays. This run has 168 modules with 17 replays, so about two hours. The Fixed52 archive expires on 2027-03-19.

## Decision needed

Approve F1 to F5, or change them. After approval: qualifier, workflow, full local rehearsal, then the exact commit for manual dispatch, once F4 is done.
