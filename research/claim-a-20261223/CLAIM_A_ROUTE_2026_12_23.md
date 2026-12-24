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

> **Fourth update, 2026-12-24.** The inequality itself is proved in Lean (**L**) on finite-dimensional rotation-stable spaces of core functions: `claim_a` in [ClaimA](lean/ClaimA.lean).
> See "The whole inequality". **Q** since [CLA2](CLA2_GREEN_2026_12_24.md). The closed form on the heavy sector follows at the end (**Q** since [CLA3](CLA3_GREEN_2026_12_24.md)), then the eigenvectors of the original Hamiltonian (**Q** since [CLA4](CLA4_GREEN_2026_12_24.md)). Light types: [separate note](LIGHT_TYPES_2026_12_24.md).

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

## The whole inequality (Q since CLA2, 2026-12-24)

    c ∫ |x| |f|²  ≤  q(f) + C ∫ |f|²       for f in W, all constituents with N ≥ 3; c > 0 and C independent of W and N.

- **Outer region, without compactness.** With rows `x_i ∈ ℝ³`, `V(x) = ½ (|x|⁴ − Σ_i |x x_i|²)`. So if `|x n|² ≤ r |x|²` for all unit `n`, then `V ≥ ½ (1 − r) |x|⁴`. A finite net of
  directions suffices, with a smaller constant. No singular values are needed ([ColourNet](lean/ColourNet.lean)).
- **Partition.** Every cut-off is a smooth function of `x/√(1 + |x|²)`. This point stays in the unit ball, so all gradients are bounded with no estimate at infinity, and the origin needs no separate cut-off.
  The functions depend on `xᵀx` only ([ColourPartition](lean/ColourPartition.lean)).
- **Assembly.** Upstream `coreForm_ims`; `cell_bound` in each cone; outside, `e₀|x|⁴` against `K|x|` ([ClassBound](lean/ClassBound.lean)).
- **Highest-weight vectors, without Lie's theorem.** `J_oi` has a largest eigenvalue on a finite-dimensional stable space. `J_ok + i J_ik` raises it by one, so it kills the top eigenspace, and the other two planes act there.
  The orthogonal complement of what these vectors generate is stable, so it is zero ([TypeStates](lean/TypeStates.lean)).

### Consequence: finitely many heavy states below any energy (L)

Call a core function *heavy* if it lies in such a `W` with some `N ≥ 3`. For every `E` the heavy `f` with `q(f) ≤ E` and `‖f‖ ≤ B` form a totally bounded set in `L²`. So there is **no infinite orthonormal sequence of heavy
core states with energy at most `E`**, across all rotation types at once ([LowEnergy](lean/LowEnergy.lean)). The gradient bound uses only `V ≥ 0` and `B ≥ −K|x|`; the rest is the qualified
`core_linear_moment_totallyBounded` (42318037096). The bound is not effective: no number of states and no energy is computed.

### Consequence: positivity on heavy states (L)

**There is one `ε > 0` with `ε ∫ |f|² ≤ q(f)` for every heavy `f`** ([HeavyPositivity](lean/HeavyPositivity.lean)). Suppose normalised heavy `f_n` had `q(f_n) → 0`.

1. By compactness a subsequence converges in norm to some `v` with `‖v‖ = 1`.
2. `⟨J_jk φ, v⟩ = 0` for every core `φ`. This is `bounded_weak_rotation` in [LocalAngularDomain](../zero-modes-20261223/lean/LocalAngularDomain.lean) (**L**), the version for sequences of the ZMI1 cut-off estimate.
3. Every heavy `f` is a sum of vectors `J_jk w`. Otherwise `W` would contain a nonzero vector killed by all `J_jk`, whose span contradicts `N ≥ 3`. So `⟨f_n, v⟩ = 0`, and `v = 0`. ∎

No group action, Haar projection or cut-off is used in step 3. `ε` is not computed. **This is not a spectral gap of the Hamiltonian:** types with `λ₂ + λ₃ ≤ 2`, the rotation-invariant sector included, are untouched.

**Earlier claim.** Our November 23 manuscript (Phase III 019, [foundations](../foundations/README.md)) already derived confinement with one constant for the same rotation types, conditional on its interfaces I1 to I4 and without external review.
The Lean proof is a different argument and does not use it.

### Tests of the statement

A proof that compiles can still say less than intended. The [relational-intelligence](https://github.com/etblink/relational-intelligence/blob/c48a5901588546decb37cf388a6bd002190ab4a7/research/RESEARCH_STATE.md) (RI) project records several ways this
goes wrong. Its results are provisional and are used here only to choose tests, not as evidence.

| RI lesson | Test here | Result |
|---|---|---|
| A calculation can pass its final test after a needed part is deleted | weaken a hypothesis and require failure | `N ≥ 2`: rejected, at the step that needs `√2 (N − 2) > ½`. Raising condition from uncut vectors: rejected. Heavy with `N ≥ 2`: rejected. All three run inside the gate |
| A conclusion needs its reasons kept with it | restate the result with upstream definitions only | `claim_a` |
| Two conditions can hide the same mistake | look for a vector that meets one condition only | `(x₂ + i x₃)³` has `N = 3` but fails the raising condition. Its type is `(3,0,0,0)`, with `λ₂ + λ₃ = 0`. So `N ≥ 3` alone would admit wrong types ([check](checks/highest_weight_witness.py), C) |
| A statement about possible cases needs a case | exhibit a type with `N ≥ 3` | below (A, polynomial part C) |
| Checks with a common source can fail together | list what the 37 modules share | upstream definitions, one toolchain, one author. The RWE proof of the frozen bound is a different argument (branching and spectra) and gives the same threshold and constant. **An independent reading of `claim_a` is still wanted** |

**The statement is not empty (A).** Let `P` be the 3×3 minor times the leading 2×2 minor of `z_k = x_{2k−1} + i x_{2k}`, `k = 1, 2, 3`. Exact computation: weight `(2,2,1,0)`, all raising conditions hold. Let `ω` span the top
eigenspace of the spin part of `J_oi` in the fermion space. That space is a line, so rotations of the other seven axes act on it trivially, and its weight is `(6,0,0,0)`. Then `φ(|x|) P ω` is a highest-weight vector with `N = 3`.

## The heavy sector (Q since CLA3)

CLA2 treats one `N` at a time and single core functions. For a closed form one needs sums of different types.

- **Mixed types without orthogonality.** Let `W` be stable, with every nonzero stable subspace containing a highest-weight vector with some `N ≥ 3`. The operator `B = H + C − c⟨x⟩`, `⟨x⟩ = √(1 + |x|²)`, commutes with the
  rotations. If `⟨B f, f⟩ < 0` for some `f ∈ W`, the compression of `B` to `W` has a negative eigenspace. It is stable, so it contains a highest-weight vector, and that vector violates the CLA2 inequality. So the inequality
  holds on `W`, with the same constants up to `C → C + c` ([MixedTypes](lean/MixedTypes.lean), [HeavySpace](lean/HeavySpace.lean)).
- **Sums of good spaces are good,** so all heavy functions together form a linear space `D`. Compactness and positivity follow on `D` as before.
- **Closed form.** The closure of `{(f, Q_α f) : f ∈ D}` embeds compactly in `L²`. The rest is standard: `ι ι*` is a compact self-adjoint operator whose nonzero eigenvectors are the eigenvectors of the form
  ([FormSpectrum](lean/FormSpectrum.lean), [HeavySpectrum](lean/HeavySpectrum.lean)).
- **`D` is not zero.** The functions `φ(|x|) ω` contain a highest-weight vector with some unknown `N₀`. The minor `Z_0 Y_1 − Z_1 Y_0`, with `Z = x_o + i x_i` and `Y = x_a + i x_b`, raises `N` by one and keeps the highest-weight
  equations. Repeat until `N ≥ 3` ([HeavyRaise](lean/HeavyRaise.lean), [HeavyNonzero](lean/HeavyNonzero.lean)). This replaces the paper argument for non-emptiness above.

**Result** ([HeavySector](lean/HeavySector.lean)): the charge form closed from `D` has a smallest eigenvalue `l₀ > 0`, finite-dimensional eigenspaces, finitely many eigenvalues below any bound, and complete eigenvectors. Gate
[CLA3](CLA3_CONTRACT_2026_12_24.md).

## Eigenvectors of the original Hamiltonian (Q since CLA4)

The step marked open before is done in Lean: eigenvectors of the form closed from the gauge-invariant heavy functions are eigenvectors of the original closed `H`. So `H` has an orthonormal sequence of eigenvectors with positive
eigenvalues tending to infinity. This is the main theorem of the October 5 manuscript (family 270), by another proof. [Statement, proof, comparison and limits](POSITIVE_EIGENVALUES_2026_12_24.md).

## What is left for Claim A

| Step | Status | Needs |
|---|---|---|
| Claim A inequality, compactness, positivity for one `N` at a time | **Q** ([CLA2](CLA2_GREEN_2026_12_24.md)) | |
| the same on the whole heavy space `D`; discrete spectrum of the form closed from `D`; `D ≠ 0` | **Q** ([CLA3](CLA3_GREEN_2026_12_24.md)) | |
| on the gauge-invariant space, eigenvectors of that form are eigenvectors of the full closed Hamiltonian | **Q** ([CLA4](CLA4_GREEN_2026_12_24.md)) | |
| `N = λ₂ + λ₃` for a type `λ`, and `D` dense in the sum of those sectors | A | classical weight theory, averaging |
| types with `λ₂ + λ₃ ≤ 2` | rotation-invariant bound states **Q** ([CLA5](CLA5_GREEN_2026_12_24.md), [record](ROTATION_INVARIANT_2026_12_24.md)); the rest A in part ([note](LIGHT_TYPES_2026_12_24.md)) | open: multiplets with `R = (ℓ,0,0,0)`, and zero energy |

**Not concluded:** a gap of the Hamiltonian, or existence or uniqueness of a ground state. The restriction argument looks standard (it is the fact that
`so(9)` is the sum of `so(8)` and a Borel subalgebra); no priority is claimed and the literature was not searched.
