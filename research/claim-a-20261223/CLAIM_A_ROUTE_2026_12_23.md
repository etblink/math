# Claim A: a shorter route to the frozen bound

Mathematics Project Lead, 2026-12-23. Labels: **Q** qualified, **L** local Lean and replay, **A** analytical, **C** computation.
Claim A is RWE's colour-cell inequality `q(f) ≥ c∫|x||f|² − C‖f‖²` for rotation types with `λ₂ + λ₃ ≥ 3`
([assessment](../colour-cell-20261223/COLOUR_CELL_ASSESSMENT_2026_12_23.md)). **It is still A.** This note covers only its first step.

> **Update, later on 2026-12-23.** The operator inequality of step 3 is proved in Lean (**L**) for the original core operators: `slice_frozen_bound` in
> [SliceBound](lean/SliceBound.lean). The section "Operator inequality in Lean" and the table of remaining steps are updated; the argument below is unchanged.
>
> **Second update, same day.** The bound for a whole rotation type at one slice is proved in Lean (**L**): `frozenEnergy_type_bound` in [SliceField](lean/SliceField.lean). See "Whole rotation type in Lean".
>
> **Third update.** CLA1 is GREEN ([record](CLA1_GREEN_2026_12_23.md)): every item marked **L** in this note is now **Q**, except in the sections "Every direction and every colour vector", "Cut-offs for the cells" and "Integrated over the valley", which are later and still **L**.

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

## Every direction and every colour vector (L)

`direction_bound` in [FrameField](lean/FrameField.lean). `X` consists of highest-weight vectors for the **original** axes. For any unit vector `u = cos s e_o + sin s q` (`q ⊥ e_o`, `|q| = 1`), any colour vector `n`
that is a row of a rotation of colours, `r ≥ 0` and every `f ∈ W`, on the slice `x n = r u`:

    √2 r (N − 2) ∫ |f|²  ≤  ½ Σ ∫ ( |p' f|² + 2 r² |z' f|² )  +  ∫ ⟨f, B(r u ⊗ n) f⟩,

with `p'`, `z'` the transverse components in the frame `(u, n)`. Every unit `u` and every unit `n` has this form (elementary, not in Lean).

**The rotation and gauge actions on functions were not needed**, contrary to my earlier plan (donors HBD20 to HBD32).

- **Frames instead of group actions.** `Σ S_kj γ_j`, `Σ S_kj R_ab x_jb` and `Σ R_ab θ_βb` satisfy the same canonical relations as the originals, with the spinor index untouched ([FrameChange](lean/FrameChange.lean)).
  The qualified bound was proved from the relations alone, so it holds in each frame. No spin lift is chosen.
- **Weights.** In the finite-dimensional `W`, the turned generators are conjugate to the original ones by one exponential: a single linear differential equation
  ([FrameExp](lean/FrameExp.lean)). So `W` is also generated by vectors of the same highest weight for the turned frame ([FrameWeights](lean/FrameWeights.lean)).
- **Colours.** `det R = 1` enters once, through `Rᵀ[e_c]ₓR = [R_c]ₓ`.

[Receipt](lean/LOCAL_RECEIPT_FRAMES_2026_12_23.json). Not staged for CI: these modules go into the next gate, together with the integrated bound.

## Cut-offs for the cells (L)

The housekeeping audit pointed out that our commutation lemma covered radial cut-offs only, while cells need functions of `xᵀx`. [AngularCutoff](lean/AngularCutoff.lean) closes this.

- `angular_gram`, `rotation_cutoff`: multiplication by any smooth function of `xᵀx` commutes with every `J_ij`, for every SU(N).
- `cut_class`: if `X` generates `W`, then `χX` has the same highest weights and generates a finite-dimensional space containing `χf` for every `f ∈ W`. So `direction_bound` applies to each cut piece, and **no projection onto a rotation type is needed**.

The cells themselves, their covering property and their gradient bound are not constructed yet.

## Integrated over the valley, for the original form (L, 2026-12-24)

Fix a unit colour vector `n` and write `x = u(x) ⊗ n + y(x)`, with `u(x) = Σ_b n_b x_b` and `y` orthogonal to `n` in colour. For every `f ∈ W`, with `q = coreForm`:

    √2 (N − 2) ∫ |u| |f|²  +  ∫ ⟨f, (B(x) − B(u ⊗ n)) f⟩  ≤  q(f).

This is `valley_bound` in [ValleyBound](lean/ValleyBound.lean). It has the full kinetic energy, the original potential and the original field.

**In one cone** (`cell_bound`, [CellBound](lean/CellBound.lean)): if `f` vanishes outside `|y| ≤ η|u|`, then

    ( √2 (N − 2) − K η ) ∫ |u| |f|²  ≤  q(f),

with `K` the growth constant of the original field (upstream `deformedFermionField_inner_lower`). For `N ≥ 3` the bracket is at least `√2 − Kη`, so one `η` serves every type.

- **Order of the argument.** For each `u` take the frame turned towards `u`; compare on that slice; return to one fixed chart, which preserves Lebesgue measure ([ValleyChart](lean/ValleyChart.lean)); integrate once.
- **Simpler than the audit's sketch.** No small part of `T` has to be kept back: the whole of `T` and `V` is used on the slice, and the field difference is linear in `y`.
- **Hypotheses** are collected in the structure `HighestWeight`. By `cut_class` they pass to `χf` for smooth `χ` of `xᵀx`.

[Receipt](lean/LOCAL_RECEIPT_VALLEY_2026_12_24.json). Not staged for CI.

## What is left for Claim A

| Step | Status | Needs |
|---|---|---|
| restriction, compression | **Q** (CLA1) | |
| operator inequality on slices | **Q** (CLA1) | |
| relations `[J_ab, J_cd]` on the smooth core; the frozen form commutes with rotations fixing `o` | **Q** (CLA1) | |
| frozen bound for a whole type at one slice, with the original fermion field | **Q** (CLA1) | |
| a core function of type `λ` lies in such a `W` (highest-weight vectors exist and generate) | A | standard for finite-dimensional modules of `so(9)`; Lie's theorem or weights |
| other directions of `u`, other frozen colour vectors | **L** | |
| `T ≥ T_n`, `V ≥ V_n`, integration over `u` | **L** | `valley_bound` |
| the bound in one colour cone | **L** | `cell_bound` |
| finite partition into cones and an outer region, functions of `xᵀx`, gradient `≤ C/\|x\|` | A | upstream `coreForm_ims`; explicit functions |
| cut pieces stay in the class of the frozen bound | **L** | `cut_class` |
| linear bound `B(x) ≥ −K\|x\|`, any `K` | **Q** (P2-C2, 43174015946) | replaces the sharp rank-two constant ([why](../maintenance/HOUSEKEEPING_AUDIT_ASSESSMENT_2026_12_23.md)) |
| region away from the valley | A | `V ≥ e₀\|x\|⁴` there |
| **then:** positivity on type-λ core states | A | `NonsingletEscape` (**L**) |

The estimate inside a cone is finished. What remains is the partition, the outer region and the existence of highest-weight vectors.

**Next:** the outer region, then the partition.

**Not concluded:** Claim A itself, a gap, discreteness, or existence or uniqueness of any state. The restriction argument looks standard (it is the fact that
`so(9)` is the sum of `so(8)` and a Borel subalgebra); no priority is claimed and the literature was not searched.
