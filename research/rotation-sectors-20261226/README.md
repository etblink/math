# Rotation sectors of type `(ℓ,0,0,0)`

Started 2026-12-26, after [EPW1](../partial-waves-20261226/EPW1_GREEN_2026_12_26.md).

1. [Even `ℓ`](RESULT_EVEN_2026_12_26.md): the spectrum on a space stable under all rotations is `[0, ∞)`. Qualified within SEC1 (step 7). **[`V_m` is exactly the space of type `(2m,0,0,0)`](RESULT_EVEN_COMPLETE_2026_12_27.md)**: the same, with its [obligation](PROOF_OBLIGATION_EVEN.md) and the [assessment](reviews/ASSESSMENT_ASSISTANT_EVEN_2026_12_27.md) of the assistant's proposal.
2. [Odd `ℓ`](PROOF_OBLIGATION_ODD.md): the plan, all obligations closed.
3. [Odd `ℓ`, first step](LOWEST_LEVEL_2026_12_26.md): the lowest fermion level has no odd part. **L**, on fermions only.
4. [Odd `ℓ`, second step](ENERGY_GAP_2026_12_26.md): a gap above the lowest level. **L**, abstract form.
5. [Odd `ℓ`, third step](SLICE_GAP_2026_12_26.md): the gap for the original frozen energy on slices along axis 8, under a hypothesis that the fourth step supplies. **L**.
6. [Odd `ℓ`, fourth step](ODD_BOUND_2026_12_26.md): the bound for actual functions of odd type, every direction, one colour axis. **L**. With an [assessment](reviews/ASSESSMENT_ODD_HANDOFF_2026_12_26.md) of an independent reuse investigation.
7. **[The sectors in the usual sense, all `ℓ`](RESULT_SECTOR_2026_12_27.md)**: irreducible, whole isotypic component, mutually orthogonal; spectrum `[0, ∞)` for even `ℓ`, discrete and positive for odd `ℓ`. **Q**, [SEC1 GREEN](SEC1_GREEN_2026_12_27.md), [report to RWE](REPORT_TO_RWE_SEC1_2026_12_27.md). Statements: [`SectorStatements`](lean/SectorStatements.lean), [read by Grok](reviews/ASSESSMENT_GROK_SECTOR_2026_12_27.md). [Contract](SEC1_CONTRACT_2026_12_27.md).
8. **[Odd `ℓ`: discrete spectrum](RESULT_ODD_2026_12_26.md)**, for each odd `ℓ > 0`: **Q**, [ODS1 GREEN](ODS1_GREEN_2026_12_27.md). [Contract](ODS1_CONTRACT_2026_12_26.md), [report to RWE](REPORT_TO_RWE_ODS1_2026_12_27.md). The files of steps 3 to 6 were compiled and replayed in that run as parts of the proof.
9. Supplements: [`OddBridge`](supplement/OddBridge.lean) (`S_ℓ = 0` for `ℓ < 0`), **L**, in no gate; [`TurnDerivative`](supplement/TurnDerivative.lean) (`J` generates the rotations), compiled and replayed in SEC1.
