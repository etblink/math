# Assessment of the outside reading of the odd-`ℓ` result

Mathematics Project Lead, 2026-12-26. Report: [BFSS Odd-Sector Formalization Audit](BFSS_Odd-Sector_Formalization_Audit.pdf) (Gemini, 15 pages), on commit `1dfd082b63f8c37cf90b17a8ceb7dc316ca02fba`. Its text is material that I checked against the repository, not evidence for the theorem.

**Verdict: the main finding is right, and it was my error.** The plan said "the target O1 is now proved in Lean". It was not. The report found no mathematical error.

## Findings

| | Finding | Checked | Settled by |
|---|---|---|---|
| 1 | O1 speaks of each `ℓ`; Lean had all odd `ℓ` together, and functions for `ℓ = 1` only | right | wording corrected at `d8134f5a`; now proved for each `ℓ`: `OddLevel.phys_ne_bot`, `OddTarget.target` |
| 2 | O1 speaks of all gauge-invariant states of the type; Lean had the closure of core functions | right | `OddTarget.weak_mem`, `S_rotation` |
| 3 | "Discrete spectrum on `S`" was an argument (A), not Lean: no theorem that `S` reduces `H₀` | right | `EigenSplit.commutes`, `spectrum_eq`; `OddTarget.Hodd_spectrum` |
| 4 | `OddHW` also allows `ℓ < 0` and `v = 0` | right, harmless as the report says: `Meets` asks for `v ≠ 0`, and `0 ≤ ‖E⁻v‖² = 2ℓ‖v‖²` excludes `ℓ < 0` | stated in the [result](../RESULT_ODD_2026_12_26.md); `ℓ > 0` is a hypothesis of `target` |
| 5 | My "correction" on gauge commutation was too broad: `OddClass.module_invariant` uses `HeavySplit.rot_invariant` | right. No **new** lemma was needed; the older one is used | reworded |
| 6 | Self-adjointness of `H₀` was not in the files opened | it is a theorem, `originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint`, used in the qualified gates RIS1 and EPW1 | now used in `OddTarget.selfAdjoint` |

## Its own arguments

- **Reduction by the resolvent** and **completeness by Haar averages** (questions 2 and 3): correct. Lean uses other proofs: a graph-limit argument already qualified in CLA7 (`Reduction.reduce`), and for completeness the projection of a state to finite-dimensional stable spaces, which needs no characters.
- **Sign, weights and witness by hand** (questions 1 and 4): agree with the Lean proofs. One slip without consequence: "`2ℓ ∈ ℤ_{>0}`, forcing `ℓ ≥ 0`" should read `ℤ_{≥0}`.
- **Independent computation of the half-turn** (question 5): agrees with ours. **No code or output came with the report** (its source 14 is "unknown_url"), so I do not count it as a second computation.
- **No odd scattering channel** (question 5): the counting `44, 84 ⊗` even `L`, `128 ⊗` odd `L` is correct.

## Not covered by the report

Lean was not run. `OddSpectrum`, `OddBound`, `OddComponent`, `ExtraCut`, `GaugeCut`, `Channel`, `Transport` and `OddTurn` were not opened. The new files (`EigenSplit`, `OddLevel`, `OddTarget`, `OddStatements`) are later than the report: **nobody outside has read them.**
