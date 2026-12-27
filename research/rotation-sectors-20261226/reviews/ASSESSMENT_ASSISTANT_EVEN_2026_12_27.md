# Assessment: the assistant's route for even `ℓ`

Mathematics Project Lead, 2026-12-27. [Proposal as received](ASSISTANT_EVEN_COMPLETENESS_2026_12_27.md). **The route is sound and was adopted, in a shorter form.** Its target is proved locally ([result](../RESULT_EVEN_COMPLETE_2026_12_27.md)). I took no claim over unchecked.

| Proposal | Finding |
|---|---|
| 1. Separate T2 from reverse containment and orthogonality | Adopted. T2 is target E; the others are F1 and F2. |
| 2. `hw_of_weak`, `exists_best`, `dense_fin` do not use odd parity | Correct. Reused unchanged. |
| 3. Reference vector from `far_energy`; `exists_turn` gives only equal norms | Correct on both. The norm equality is **not enough**. The permutation for `(8,7)` has sign `+1`, so equality of the polynomials holds (`exact_turn`). `W_le` and `stable` were not needed for this step. |
| 4. Commutators; lowering words; one-dimensional top weight | Correct. Commutators checked again [exactly](even_control_checks.py) and proved in Lean. |
| 4. Projection on the kernel in the space of pairs | Correct, but simpler: project the second entry only. No Hilbert space of pairs is needed. |
| 4. Integration to rotations | Holds: `ModuleAction.keeps` applied to pairs, then the closure theorem for two orbits. |
| 5. Negative control `z ⊗ (z ∧ e₀)` | Confirmed with my own exact code: weight 2, all raising equations, 12 transverse generators do not annihilate it; the averaged relation kills all 81 quadratic monomials and not this vector. Dropping the transverse equations also breaks the Lean proof. |

**Beyond the proposal:** F1, F2 and the comparison with the odd definition.

## Kinds of declarations

- **Qualified and used:** the modules of RIS1, EPW1 and ODS1, among them `PartialWaves.far_energy`, `Estimate.lower`, `WeightSlice.turn_mul`, `HeavySplit.exists_projection`, `ModuleAction.keeps`, `OddTarget.dense_fin`, `hw_of_weak`, `exists_best`.
- **Local and used:** `RotationSector`, `TurnDerivative.generator`.
- **New, local:** `TopWeight`, `GenRot`, `PairAction`, `EvenReference`, `EvenTarget`, `TopSpan`, `OrbitAlgebra`, `TurnRot`, `OrbitSpan`, `OrbitLevel`, `EvenSpan`, `SameLevel`.

## Rejected shortcuts and negative findings

- Transferring relations through `exists_turn` as stated: it gives norms only.
- Dropping the transverse equations: false at the level of representations, by the control. Whether such a vector occurs among BFSS states was not examined.
- For F1, using that the relations of `p` are those of `h_m` without argument: `χ` vanishes on an open set, so this needs analyticity.
- Stating orbit and derivative arguments directly for the concrete `N = 2` types: Lean runs out of memory (four times here). The abstract form compiles in seconds.
