# ODS1 candidate contract (2026-12-26)

**For every odd `ℓ > 0` the relative SU(2) BFSS Hamiltonian has purely discrete, positive spectrum on the closed span `S_ℓ` of the gauge-invariant core functions of type `(ℓ,0,0,0)`.**

**Status: GREEN, run 52081288842, 2026-12-27: [qualification record](ODS1_GREEN_2026_12_27.md).** The tested version of this file is that of commit `d80c173ef9072392bb57aa3b4293ee07b06b7571`; only this status line was changed since. One job. Sentinel `BFSS_ODS1_STRICT_PASS`, 148 `MODULE … PASS` lines, 3 `CONTROL … REJECTED as expected` lines.

This is the [proposal](CONTRACT_PROPOSAL_ODD_2026_12_26.md) that the owner approved on 2026-12-26 at commit `4488190380a1c8baf99cb417b5df55afda5e14f1`. F1 to F5 are unchanged in substance; module count, donors, receipts and controls are now exact. The wording was amended on 2026-12-27, W1 to W6 of the [amendment](ODS1_AMENDMENT_PROPOSAL_2026_12_27.md), approved by the owner. No Lean file, module, control or test changed.

## F1. Statements

`H₀` is the original relative SU(2) Hamiltonian on the gauge-invariant states, as in RIS1 and EPW1. `D_ℓ` and `S_ℓ` are defined in the [result](RESULT_ODD_2026_12_26.md). All statements are for every odd `ℓ`; T1 and T6 need `ℓ > 0`. No other hypothesis. For `ℓ < 0`, `S_ℓ = 0`, and T2 to T5 and T7 are empty.

| | Statement | Declaration |
|---|---|---|
| T1 | `D_ℓ` is infinite-dimensional | `OddLevel.phys_infinite` |
| T2 | every gauge-invariant state that satisfies the highest-weight equations of `(ℓ,0,0,0)` weakly is in `S_ℓ` | `OddTarget.weak_mem` |
| T3 | `S_ℓ` is stable under all rotations | `OddTarget.S_rotation` |
| T4 | `S_ℓ` is the range of an orthogonal projection that commutes with `H₀` | `OddTarget.proj_commutes` |
| T5 | the restriction of `H₀` is self-adjoint | `OddTarget.Hodd_selfAdjoint` |
| T6 | **its spectrum, as a set of complex numbers, is the set of its eigenvalues: infinite, finite below any bound, all at least some `ε > 0`** | `OddTarget.Hodd_spectrum`, `F_infinite`, `F_discrete`, `F_positive` |
| T7 | finite multiplicities; the eigenvectors span a dense subspace of `S_ℓ` | `OddTarget.F_finite`, `span_eq` |

"Purely discrete, positive" is T5, T6 and T7 together. The heading of T6 in the file is short for this; T6 alone does not give finite multiplicity.

[`OddStatements`](gate/OddStatements.lean) writes out `D_ℓ`, `S_ℓ` and T1 to T7. It compiles and adds no mathematics. The restriction and its spectrum are defined in `OddTarget` and `ReducedSpectrum`, eigenvectors in `PhysicalSpectrum`, `H₀`, `J` and the rotations upstream, as in RIS1 and EPW1.

**Title:** "For every odd `ℓ > 0` the relative SU(2) BFSS Hamiltonian has purely discrete, positive spectrum on the closed span `S_ℓ` of the gauge-invariant core functions of type `(ℓ,0,0,0)`." The word "sector" only with this remark: that `S_ℓ` is the whole sector is **A**. It uses T2, T3, Peter–Weyl, and that `J` generates the rotations (`TurnDerivative.generator`, L, not in the gate).

## F2. What is built

| Part | Modules | Pinned by |
|---|---|---|
| Modules also in EPW1 | 111, from source (the proposal said 108; three modules in `rwe-crosswalk-20261223` had been missed in the count) | the blob in the EPW1 qualifier |
| Modules also in CLA7 | 3 (`Reduction`, `ChargeClosure`, `DiscretePart`) | the blob in the CLA7 qualifier |
| New | 34, from source, about 6,000 lines | blob; equal to the approved commit |
| Donors in `lean/`, Fixed52 archive | as in EPW1, and three more donors, checked: `P3AuxHardyG18HBD62RotationFactorDerivatives`, `BFSSUGC1FullCoreGaugeAction`, `SU2RealGammaProbe` | blob; the archive as in EPW1 |

Axioms, forbidden words, strict flags, one job: as in EPW1. Large modules first, one at a time.

## F3. Replay

As E4 of EPW1: a module whose compiled file has the SHA-256 of a file replayed in an earlier GREEN run inherits that replay, if all modules of this list that it imports inherit too. The hashes are read from the stored receipts of RIS1 (run 51972620608), EPW1 (52016781890) and CLA7 (51737189051), whose own SHA-256 are the ones GitHub recorded. `lean/` is the same Git tree in all three tested commits and here. The 34 new modules are always replayed. **For up to 114 modules the replay evidence is that of the earlier runs.**

## F4. Independent reading

- Done: Gemini, on the first version ([report](reviews/BFSS_Odd-Sector_Formalization_Audit.pdf), [assessment](reviews/ASSESSMENT_GEMINI_ODD_2026_12_26.md)).
- Done, as required before dispatch: Gemini read `gate/OddStatements.lean` (blob `22897c975ea7a6f69ece1b4f7da7218472b5c30d`, the one tested) and answered whether `mem_core`, `mem_space` and T1 to T7 say what F1 says. No Lean statement was found wrong; the wording of this contract was amended. [Report](reviews/Critical_Audit_of_OddStatements.lean.pdf), [assessment with its limits](reviews/ASSESSMENT_GEMINI_STATEMENTS_2026_12_27.md). Accepted by the owner on 2026-12-27.

## F5. Controls

Each changes one statement in a copy of [`OddStatements`](gate/OddStatements.lean), which must then fail with **exactly one error** that shows the mismatch.

| Control | Change | Expected |
|---|---|---|
| `no_so7` | T2 without the condition on `J_ij` | the trivial identity is given where `= 0` is needed |
| `negative_l` | `ℓ < 0` for `0 < ℓ` in T1 | `ℓ < 0` is given where `0 < ℓ` is needed |
| `finite_levels` | "finite" for "infinite" in T6 | type mismatch between the two statements |

## What GREEN would not give

- a gap of `H₀`, whose spectrum is `[0, ∞)`; a value for `ε`;
- anything about even `ℓ`, zero-energy states, or the multiplet label `R`;
- that `S_ℓ` is the whole isotypic sector: this is A, see the remark in F1;
- novelty: [arXiv:2611.31649](https://arxiv.org/abs/2611.31649) would imply part of it, if correct;
- `SU(N)` for `N > 2`, the centre of mass, physical validity.

RIS1, EPW1 and CLA5 to CLA7 stay independent results.

## Local evidence (L)

[Rehearsal receipt](ods1_local_receipt.json): the exact [qualifier](qualify_ods1.py), all five modes. Workflow: [`bfss-ods1-odd-types-strict.yml`](../../.github/workflows/bfss-ods1-odd-types-strict.yml), dispatch-only, main-only.

- 148 modules compiled, 500 axiom reports, standard axioms only; three controls rejected with one error each. Build 66 minutes on two cores; about 90 minutes expected for the CI job, from the times of EPW1.
- Replay: 34 own, 114 inherited. All 114 compiled files equal those replayed in RIS1, EPW1 or CLA7. The 34 new files equal the [earlier receipt](lean/LOCAL_RECEIPT_2026_12_26.json).
- The preflight was given twelve wrong inputs and refused each: a changed new file, a changed EPW1 file, an approved commit without the files, a wrong receipt digest, the receipt of another run, a missing receipt, a new module not marked as new, a missing root, an unlisted donor, a changed donor, an unlisted archive import, a wrong module order.
- The Fixed52 archive 17327040900 is present with the pinned digest and expires on 2027-03-19.
- Not covered locally: the source build from scratch. `lake` reused an existing build of the same sources. CI does it, as in EPW1.
