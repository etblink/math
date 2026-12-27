# Proposed contract ODS1

Mathematics Project Lead, 2026-12-26. **Approved by the owner on 2026-12-26, F1 to F5, at commit `4488190380a1c8baf99cb417b5df55afda5e14f1`.** Implemented in the [ODS1 contract](ODS1_CONTRACT_2026_12_26.md). The text below is the proposal as approved. It follows the [EPW1 contract](../partial-waves-20261226/EPW1_CONTRACT_2026_12_26.md); only what differs is explained.

## F1. Statements

`H₀` is the original relative SU(2) Hamiltonian on the gauge-invariant states, as in RIS1 and EPW1. `D_ℓ` and `S_ℓ` are defined in the [result](RESULT_ODD_2026_12_26.md). All statements are for every odd `ℓ`; T1 and T6 need `ℓ > 0`. No other hypothesis.

| | Statement | Declaration |
|---|---|---|
| T1 | `D_ℓ` is infinite-dimensional | `OddLevel.phys_infinite` |
| T2 | every gauge-invariant state that satisfies the highest-weight equations of `(ℓ,0,0,0)` weakly is in `S_ℓ` | `OddTarget.weak_mem` |
| T3 | `S_ℓ` is stable under all rotations | `OddTarget.S_rotation` |
| T4 | `S_ℓ` is the range of an orthogonal projection that commutes with `H₀` | `OddTarget.proj_commutes` |
| T5 | the restriction of `H₀` is self-adjoint | `OddTarget.Hodd_selfAdjoint` |
| T6 | **its spectrum, as a set of complex numbers, is the set of its eigenvalues: infinite, finite below any bound, all at least some `ε > 0`** | `OddTarget.Hodd_spectrum`, `F_infinite`, `F_discrete`, `F_positive` |
| T7 | finite multiplicities; the eigenvectors span a dense subspace of `S_ℓ` | `OddTarget.F_finite`, `span_eq` |

[`OddStatements`](gate/OddStatements.lean) writes the definitions and T1 to T7 out. It compiles and adds no mathematics.

**Title:** "For odd `ℓ` the relative SU(2) BFSS Hamiltonian has purely discrete, positive spectrum on the closed span `S_ℓ` of the core functions of type `(ℓ,0,0,0)`." The word "sector" only with the remark that `S_ℓ` is the whole sector by T2, T3 and Peter–Weyl (A).

## F2. What is built

| Part | Modules | Pinned by |
|---|---|---|
| Modules also in EPW1 | 108, from source | the blob in the EPW1 qualifier |
| Modules also in CLA7 | 3 (`Reduction`, `ChargeClosure`, `DiscretePart`) | the blob in the CLA7 qualifier |
| New | 34, from source, about 6,000 lines | blob; equal to the approved commit |
| Donors in `lean/`, Fixed52 archive | as in EPW1; new donor imports must be checked against `lean/` before the rehearsal | as in EPW1 |

Axioms, forbidden words, strict flags, one job: as in EPW1. Large modules first, one at a time.

## F3. Replay

As E4 of EPW1: a module whose compiled file has the SHA-256 of a file replayed in an earlier GREEN run inherits that replay. The new modules are replayed.

## F4. Independent reading

- Done: Gemini, on the first version ([report](reviews/BFSS_Odd-Sector_Formalization_Audit.pdf), [assessment](reviews/ASSESSMENT_GEMINI_ODD_2026_12_26.md)).
- **Required before dispatch:** someone who did not write it reads `gate/OddStatements.lean` and answers: do `mem_core`, `mem_space` and T1 to T7 say what F1 says?

## F5. Controls

Each must fail at the mismatch. Proposed from those already tried locally: `no_so7` (T2 without the condition on `J_ij`), `negative_l` (T1 for `ℓ < 0`), and one in T6 that says `Λ` is finite. The exact error counts are fixed in the rehearsal and written into the contract before approval of the commit.

## What GREEN would not give

- a gap of `H₀`, whose spectrum is `[0, ∞)`; a value for `ε`;
- anything about even `ℓ`, zero-energy states, or the multiplet label `R`;
- that `S_ℓ` is the whole isotypic sector: this uses Peter–Weyl (A);
- novelty: [arXiv:2611.31649](https://arxiv.org/abs/2611.31649) would imply part of it, if correct;
- `SU(N)` for `N > 2`, the centre of mass, physical validity.

## Decision needed

Approve F1 to F5, or change them. After approval: qualifier, workflow, full local rehearsal, then the exact commit for manual dispatch. The Fixed52 archive expires on 2027-03-19.
