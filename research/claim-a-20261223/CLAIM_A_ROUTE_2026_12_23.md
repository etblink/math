# Claim A: a shorter route to the frozen bound

Mathematics Project Lead, 2026-12-23. Labels: **Q** qualified, **L** local Lean and replay, **A** analytical, **C** computation.
Claim A is RWE's colour-cell inequality `q(f) ≥ c∫|x||f|² − C‖f‖²` for rotation types with `λ₂ + λ₃ ≥ 3`
([assessment](../colour-cell-20261223/COLOUR_CELL_ASSESSMENT_2026_12_23.md)). **It is still A.** This note covers only its first step.

> **Update, later on 2026-12-23.** The operator inequality of step 3 is proved in Lean (**L**) for the original core operators: `slice_frozen_bound` in
> [SliceBound](lean/SliceBound.lean). The section "Operator inequality in Lean" and the table of remaining steps are updated; the argument below is unchanged.
>
> **Second update, same day.** The bound for a whole rotation type at one slice is proved in Lean (**L**): `frozenEnergy_type_bound` in [SliceField](lean/SliceField.lean). See "Whole rotation type in Lean".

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

## Operator inequality in Lean (L)

Freeze colour `c` at `r e_o` and let the other two colours vary over `ℝ¹⁸`. For every function in the original smooth core, and any two planes `(a,b)`, `(a',b')` not containing `o`
(five distinct axes), integrated over the slice:

    ½ Σ_{k≠o} ( ‖p_k f‖² + 2r² ‖z_k f‖² ) + ½ √2 r Σ β_rs ⟨θ_r f, θ_s f⟩  ≥  √2 r ( ⟨(J_ab + J_a'b') f, f⟩ − 2 ‖f‖² ).

`J` is the full rotation generator of ZMR1. The first sum runs over both unfrozen colours.

- **Fermions without spectra.** The one-body matrix of `B_n/(√2 r) − (S_ab + S_a'b')` is `P − Pᵀ`, where `P` is a sum of three Hermitian projections. So the form is at least `−½ tr P = −10`. The trace, 20, is computed
  for the original gamma matrices and any unit colour vector (`oneBody`, `oneBody_trace`). This replaces the numerical check.
- **Oscillators without spectra.** Two squares: `‖p f − iω z f‖² ≥ 0` for one direction and its analogue for one plane.
- **Source.** `fermionField_rankOne`: the original massless fermion field at `r e_o ⊗ n` is exactly `½ √2 r Σ β_rs θ_r θ_s`.

Modules: [FrozenInequality](lean/FrozenInequality.lean), [FrozenForm](lean/FrozenForm.lean), [FrozenSource](lean/FrozenSource.lean), [SliceBound](lean/SliceBound.lean); [receipt](lean/LOCAL_RECEIPT_2026_12_23.json).
**Limits:** one slice at a time. (The fermion term, written here as the form of `β`, is identified with the field in the next section.)

## Whole rotation type in Lean (L)

Same slice. `X` is a set of core functions of highest weight, all with `(J_ab + J_a'b') v = N v`, and `W` the finite-dimensional space generated from `X`. For every `f ∈ W` the frozen energy, with the original
fermion field at `r e_o ⊗ e_c`, is at least `√2 r (N − 2) ∫|f|²`. Exact statement: [CLA1 contract](CLA1_CONTRACT_2026_12_23.md).

- **Relations.** `[J, J]` follows from the canonical relations by finite algebra ([GeneratorRelations](lean/GeneratorRelations.lean)). The frozen energy commutes with rotations fixing `o`.
- **Slices.** Restriction to a slice is not injective on `W`. It does not matter: an operator symmetric for the slice form maps the kernel of restriction into itself, so it descends to the image ([TypeBound](lean/TypeBound.lean)).
- **Correction to steps 1 and 2 above.** They take a single highest-weight vector `v`. That covers one irreducible copy only, and a state of type `λ` can be spread over several copies, for which
  a bound on each copy separately is not enough. The lemmas are now stated for a set `X` of highest-weight vectors; the proof is the same.

## What is left for Claim A

| Step | Status | Needs |
|---|---|---|
| restriction, compression | **L** | |
| operator inequality on slices | **L** | |
| relations `[J_ab, J_cd]` on the smooth core; the frozen form commutes with rotations fixing `o` | **L** | |
| frozen bound for a whole type at one slice, with the original fermion field | **L** | |
| a core function of type `λ` lies in such a `W` (highest-weight vectors exist and generate) | A | standard for finite-dimensional modules of `so(9)`; Lie's theorem or weights |
| other directions of `u`, other frozen colour vectors | A | rotation and gauge actions on the core (donors HBD20 to HBD32, **Q**) |
| `T ≥ T_n`, `V ≥ V_n`, integration over `u` | A | Fubini |
| cells: finite partition in `xᵀx`, gradient `≤ C/\|x\|`, `B(y) ≥ −8√2\|y\|` for rank ≤ 2 | A | upstream `coreForm_ims`; explicit functions |
| region away from the valley | A | `V ≥ e₀\|x\|⁴` there |
| **then:** positivity on type-λ core states | A | `NonsingletEscape` (**L**) |

The frozen bound itself is finished at one slice. What remains is mostly analysis: directions, Fubini and cells.

**Next:** other directions of `u` and other frozen colour vectors, then integration over `u`.

**Not concluded:** Claim A itself, a gap, discreteness, or existence or uniqueness of any state. The restriction argument looks standard (it is the fact that
`so(9)` is the sum of `so(8)` and a Borel subalgebra); no priority is claimed and the literature was not searched.
