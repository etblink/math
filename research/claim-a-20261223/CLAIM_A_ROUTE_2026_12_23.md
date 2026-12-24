# Claim A: a shorter route to the frozen bound

Mathematics Project Lead, 2026-12-23. Labels: **Q** qualified, **L** local Lean and replay, **A** analytical, **C** computation.
Claim A is RWE's colour-cell inequality `q(f) ≥ c∫|x||f|² − C‖f‖²` for rotation types with `λ₂ + λ₃ ≥ 3`
([assessment](../colour-cell-20261223/COLOUR_CELL_ASSESSMENT_2026_12_23.md)). **It is still A.** This note covers only its first step.

## The step

Fix a unit colour vector `n`, and let `u = xn`, `r = |u|`. The frozen energy `h = T_n + V_n + B_n` should satisfy `h ≥ √2 r (N − 2)` on states of type `λ`, with `N = λ₂ + λ₃`.
The existing proof needs the Spin(9) → Spin(8) branching theorem, the oscillator spectrum and a count of weights level by level. The proof below
needs none of the three.

## New argument

Take `u` along axis 1. Let `v` be a highest-weight vector for the planes (12), (34), (56), (78).

1. **Restriction (L).** The raising conditions say `J₁ⱼ v = −i J₂ⱼ v` for `j ≥ 3`, and `J₁₂ v = λ₁ v`. So `J₁ⱼ v` is already produced by rotations that fix axis 1. By induction on words,
   the rotations fixing axis 1 generate the **whole** type from `v`. (`generated_eq`)
2. **Compression (L).** Let `F` be the finite-dimensional space of slices at `u` of functions of the type, and `T` the frozen energy compressed to `F`. `T` commutes with rotations fixing axis 1.
   By 1, every eigenspace of `T` contains a vector `y ≠ 0` with `(J₃₄ + J₅₆) y = N y`. So a lower bound for `T` on such vectors is a lower bound on all of `F`. (`form_bound`)
3. **Operator inequality.** On slices at `u`, `h ≥ √2 r (J₃₄ + J₅₆ − 2)`. It is a sum of two parts:
   - oscillators: `T_n + V_n ≥ √2 r (8 + |L₃₄ + L₅₆|)`, since in one plane `n₊ + n₋ ≥ |n₊ − n₋|` (A);
   - fermions: `B_n ≥ √2 r (|S₃₄ + S₅₆| − 10)`, exact minimum −10 from the one-body spectrum (C, [check](checks/frozen_inequality.py), [output](checks/frozen_inequality_output.txt)).
4. On `y` the inequality reads `√2 r (N − 2)`, which is the claim at `u`. Rotations carry it to every other direction. ∎ (A)

**Checked separately (C):** step 1 on seven modules of dimension 1 to 128, with the sign conventions of the Lean statement. **Control:** with three planes the fermion
minimum is −12, so the constant 2 becomes 4. The two-plane functional is the right one.

**Consistency:** 1 and 2 give again that every transverse type in `λ` has `ν₁ + ν₂ ≥ λ₂ + λ₃`, which the sector note proved with determinants.

## What is left for Claim A

| Step | Status | Needs |
|---|---|---|
| restriction, compression | **L** ([WeightRestriction](lean/WeightRestriction.lean), [CompressionBound](lean/CompressionBound.lean), [receipt](lean/LOCAL_RECEIPT_2026_12_23.json)) | |
| relations `[J_ab, J_cd]` on the smooth core, all planes | A | finite algebra; ZMR1 has the charge relations |
| operator inequality of step 3 | A, fermion part C | per-plane oscillator bound; a 32-dimensional quadratic form |
| slices at `u`, `T ≥ T_n`, `V ≥ V_n` | A | one-colour-direction Fubini argument |
| other directions of `u` | A | rotation action on the core (donors HBD20 to HBD32, **Q**) |
| cells: finite partition in `xᵀx`, gradient `≤ C/\|x\|`, `B(y) ≥ −8√2\|y\|` for rank ≤ 2 | A | upstream `coreForm_ims`; explicit functions |
| region away from the valley | A | `V ≥ e₀\|x\|⁴` there |
| **then:** positivity on type-λ core states | A | `NonsingletEscape` (**L**) |

Representation theory, which I had listed as the main cost, is reduced to the first two rows. The analytical work in the middle rows is now the larger part.

**Next:** the operator inequality of step 3 in Lean.

**Not concluded:** Claim A itself, a gap, discreteness, or existence or uniqueness of any state. The restriction argument looks standard (it is the fact that
`so(9)` is the sum of `so(8)` and a Borel subalgebra); no priority is claimed and the literature was not searched.
