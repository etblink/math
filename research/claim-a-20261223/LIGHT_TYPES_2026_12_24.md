# Rotation types with `λ₂ + λ₃ ≤ 2`

Mathematics Project Lead, 2026-12-24. Labels as usual: **L** local Lean, **A** analytical (written by one author, not reviewed), **C** exact finite computation. SU(2) model, `N = λ₂ + λ₃`, *heavy* means `N ≥ 3`, *light* `N ≤ 2`.

## Answer

The valley estimate says nothing about light types. Supersymmetry does. Each charge commutes with `H`, so it carries heavy eigenvectors to partners with the same energy, and partners can be light. Write the positive-energy part as multiplets
`S ⊗ R`, where `S = 44 + 84 + 128` is moved by the charges and `R` is a rotation type that they do not see.

1. **(A)** On all multiplets with `R ≠ (ℓ,0,0,0)` together, `H` has purely discrete spectrum, with no eigenvalue below the lowest heavy one, finite multiplicities and complete eigenvectors. Discreteness is now proved in Lean (**Q**, [CLA7](CLA7_GREEN_2026_12_24.md)) for the space that the charges generate from the heavy functions, [record](DISCRETE_PART_2026_12_24.md); that this space is the sum of these multiplets stays A.
2. **(A)** So two parts of the spectrum are left open: multiplets with `R = (ℓ,0,0,0)`, and zero energy.
3. **(Q, [CLA5](CLA5_GREEN_2026_12_24.md))** There are infinitely many **rotation-invariant** eigenvectors with positive energies tending to infinity. No ground state is assumed. [Record](ROTATION_INVARIANT_2026_12_24.md). The proof there is shorter than section 3 below and replaces it.
4. **(Q, [CLA5](CLA5_GREEN_2026_12_24.md))** The transfer principle behind 1 and 3: `partner`, `partner_light`, `partner_singlet` in [Partners](lean/Partners.lean). They are implications; the record under 3 supplies the function they need.

**Prior work.** The multiplet form, and scattering only for `R = (ℓ,0,0,0)`, are in [arXiv:2611.14512](https://arxiv.org/abs/2611.14512) and arXiv:2611.17325, argued from asymptotic states. The first also argues for 3, starting from the ground state and its
tail. Our [November 23 receipt 006](../foundations/PHASE_III_PARTNER_CONFINEMENT_006_RECEIPT_2026_11_23.md), section M4, has the transfer for `R = 84, 128` under stated hypotheses. New here: 1 rests on the CLA2 inequality instead of asymptotics, 3 needs no
ground state, and the transfer is checked in Lean. No wider literature search was made.

## 1. Which multiplets contain a heavy type

`S ⊗ R` contains a heavy type exactly when `R ≠ (ℓ,0,0,0)`.

- The product of the highest weights of `84 = (1,1,1,0)` and `R = ρ` occurs, with `N = 2 + ρ₂ + ρ₃`. This is at least 3 unless `ρ₂ = ρ₃ = 0`, that is `R = (ℓ,0,0,0)`.
- Every type in `S ⊗ (ℓ,0,0,0)` has highest weight `ℓe₁ + μ`, `μ` a weight of `S`, and `|μ₂| + |μ₃| ≤ 2` for these.

Checked for all 105 types `R` with `ρ₁ ≤ 4` (C, [script](checks/light_types.py), [output](checks/light_types_output.txt)).

On a multiplet `H` acts as `1 ⊗ h_R`. If one type `V ⊂ S ⊗ R` is heavy, `h_R` is the restriction of `H` to a heavy sector, so it has compact resolvent and is bounded below by the heavy bound. All these `R` embed in the heavy space at once, so the statement
holds for them together. This uses: the closed charges square to `H` (CSQF2, **Q**) and anticommute (CELL1, **Q**), the heavy sector reduces `H` ([CLA4](CLA4_GREEN_2026_12_24.md), **Q**), and the strong form of the anticommutation and the internal rotation `J_S = (i/16H)·Σ γ^{ij} QQ`, up to convention (A).

## 2. The transfer in Lean

`partner`: let `φ` be a gauge-invariant core function and `W` a product of charges. If `Wφ` is not orthogonal to some gauge-invariant heavy function, then `φ` is not orthogonal to some eigenvector of `H` with positive eigenvalue.
If moreover `φ` is orthogonal to all of these heavy functions, there is an eigenvector with the same property (`partner_light`). If `φ` is rotation invariant, there is a rotation-invariant one (`partner_singlet`).

Reason: `⟨Wφ, u⟩ = ⟨φ, W*u⟩` for a heavy eigenvector `u`, and `W*u` is an eigenvector with the same eigenvalue. [Receipt](lean/LOCAL_RECEIPT_PARTNERS_2026_12_24.json).

## 3. Rotation-invariant bound states: the first argument (A)

> Kept for its description of the space and the count 2066. For existence use the [Lean proof](ROTATION_INVARIANT_2026_12_24.md).

**Structure of the space.** At a point `x` (three rows of colour `x^a ∈ ℝ⁹`) with three different singular values put `c(y)_α = Σ_a (y^a·γ)_{αβ} θ^a_β` for `y = xT`, `T` a symmetric function of the 3×3 matrix `xᵀx`. If `T, T'` satisfy `tr(xᵀx T T') = 0`, then `c(xT)` and `c(xT')`
anticommute, and `{c(y)_α, c(y)_β} = |y|² δ_αβ`. There are three independent choices of `T`, the first `T = 1`. So the 48 fermions split into three sets of 16, each a spinor under rotations and invariant under gauge transformations, and on this region

> physical states = `S ⊗ S ⊗ S ⊗` (ordinary gauge-invariant functions of `x`), and the rotation generator is the sum of the four obvious ones.

One sign has to be settled: whether the functions are ordinary or change sign under half-turns of two principal axes. Following the spin lift along the half-turn gives traces of the same sign, so they are ordinary.
**Independent test (C):** this predicts `dim (S⊗S⊗S)^K` rotation-invariant components, `K` the stabilizer. The result is `(7898 + 3·122)/4 = 2066`, the number found by different counts in this repository and by RWE. The opposite sign gives 1883.

**A singlet with a heavy partner at large momentum.** `S ⊗ S` contains 84. So there is a smooth, compactly supported, rotation- and gauge-invariant `φ` in `84 ⊗ 84`, first factor `S`, second in the other two. Even polynomials in the first 16 fermions act on `S` as all
even operators, so a homogeneous polynomial `W` of degree 16 has `W(c(x)) φ = h`, `h ≠ 0` of type `(2,2,2,0)`. Its `N` is 4: `h` is heavy.

Let `G = |x|²/2`. Since `[Q_α, G]` is `c(x)_α` up to a factor of modulus one, `e^{−itG} W(Q) e^{itG} φ` is a polynomial in `t` with leading term `t^{16} h` (same factor). So with `φ_t = e^{itG} φ`,

    ⟨W(Q) φ_t, e^{itG} h⟩ = t¹⁶ ‖h‖² + O(t¹⁵)   up to that factor.

`e^{itG} h` is heavy and `φ_t` is rotation invariant. By section 2, rotation-invariant eigenvectors with positive energy exist.

**Infinitely many.** Let `P` project on the closed span of all partners of heavy eigenvectors, and suppose only finitely many energies occurred among its rotation-invariant vectors. Each comes with a finite-dimensional space, so together these would span a finite-dimensional space, on which `W(Q)` is bounded by some `C`. Then
`|⟨W(Q) φ_t, e^{itG}h⟩| = |⟨W(Q) P φ_t, e^{itG}h⟩| ≤ C ‖φ‖ ‖h‖` for all `t`, a contradiction. Below any energy there are finitely many, so they tend to infinity. ∎ (A)

Splitting the 2066 components by the type of the first pair gives 547, 555 and 964 for 44, 84 and 128 (C). This is a statement at a point `x`, not about eigenvectors.

## 4. What can be stated for `R = (ℓ,0,0,0)`

Scoping. Except for the first target below, nothing in this section is proved; the two 2026 preprints were read in part, and neither has been checked by us.

**The parity of `ℓ` matters.** The gauge transformation that exchanges the two particles sends `n → −n` and the free fermions to minus themselves. [arXiv:2611.14512](https://arxiv.org/abs/2611.14512), section 3.2, concludes that scattering states have `R = (ℓ,0,0,0)` with **even** `ℓ` only. Our earlier remark that this
whole family should be continuous was too broad.

| `R` | Expected spectrum | Basis |
|---|---|---|
| not `(ℓ,0,0,0)` | discrete | section 1, A |
| `(ℓ,0,0,0)`, `ℓ` odd | no scattering channel, so eigenvectors only | the selection rule; that nothing else is left needs asymptotic completeness, claimed for the physical Hamiltonian in [arXiv:2611.31649](https://arxiv.org/abs/2611.31649) (preprint) |
| `(ℓ,0,0,0)`, `ℓ` even | continuous, from 0 to infinity; embedded eigenvalues not excluded | the same |

**Update, 2026-12-26.** For rotation types of *states* the even case is proved in Lean: the spectrum is `[0, ∞)` on the spaces `W_m` (**Q**, [EPW1](../partial-waves-20261226/EPW1_GREEN_2026_12_26.md)) and on larger spaces `V_m` that are stable under rotations (L, [record](../rotation-sectors-20261226/RESULT_EVEN_2026_12_26.md)). A [plan for odd `ℓ`](../rotation-sectors-20261226/PROOF_OBLIGATION_ODD.md) exists. This is not the statement about the multiplet label `R` in the table.

**Update, 2026-12-27.** Odd `ℓ` is settled: `S ⊗ (ℓ,0,0,0)` contains the sector `(ℓ+2,0,0,0)`, where ODS1 gives discrete spectrum ([record](../multiplets-20261227/RESULT_2026_12_27.md); L for the subspace, A for the labels). A complete argument for the labels `R`, without eigenvectors, is in [this note](../multiplets-20261227/MULTIPLET_LABELS_2026_12_28.md); it replaces the sketch in section 1. The next paragraph is the state of 2026-12-24.

**The valley estimate does not reach odd `ℓ`.** Every type in `S ⊗ (ℓ,0,0,0)` has `N ≤ 2`, where the frozen bound is at most zero. The label `R` is defined through the charges and `H^(−1/2)`, so it is not a condition on functions near the valley. A local proof would need another idea.

**First target: the spectrum of `H` is `[0, ∞)`. Done (Q, [CLA6](CLA6_GREEN_2026_12_24.md)), [record](SPECTRUM_2026_12_24.md).** De Wit, Lüscher and Nicolai proved this kind of statement in 1989 for these models. For the original operator it says:

> for every `E ≥ 0` and `ε > 0` there is `ψ ∈ dom H` with `‖ψ‖ = 1` and `‖(H − E)ψ‖ < ε`.

With `H ≥ 0` this gives the whole spectrum. It settles two points left open in the earlier records: `H` has **no** spectral gap above zero, and the eigenvalues of CLA4 and CLA5 are not isolated points of the spectrum. It does not say whether zero is an eigenvalue.

*Outline, as planned.* The proof found is simpler: the lowest fermion state is an explicit covariant function of the valley direction, so neither averaging nor cone charts are needed. Far out in the valley, at distance `r`, take a slowly varying wave in `r`, times the ground state of the transverse oscillators (frequency of order `r`), times the lowest fermion state. By power counting the largest error is the coupling of the transverse coordinates (size `r^(−1/2)`) to
the fermions, so the error tends to zero as `r → ∞` with no corrections to the wave function. The hard step is gauge invariance. Averaging a function near one colour direction over the group loses a power of `r` in the norm, more than the error gains. So the function must be built invariant, from the leading
colour direction of `x`, defined up to sign. The cone charts of CLA2 (`ValleyChart`, `FrameField`) are the natural donors.

## Limits

- The argument of section 3 is not in Lean and has not been read by anyone else; its conclusion is now proved in Lean another way. Its weakest points are the sign argument (tested only by the count) and smoothness of the splitting on the region of different singular values.
- Nothing about the energies themselves. The published value 6.53 is neither used nor confirmed.
- **Nothing about zero energy.** Partners of a zero-energy state vanish. This note does not treat multiplets with `R = (ℓ,0,0,0)`. That `H` has no gap above zero is proved [separately](SPECTRUM_2026_12_24.md).

## Next

1. ~~The witness in Lean~~ done, [record](ROTATION_INVARIANT_2026_12_24.md).
2. ~~The spectrum of `H` is `[0, ∞)`, in Lean~~ done, [record](SPECTRUM_2026_12_24.md).
3. ~~Statement 1 in Lean~~ done without the labels `R`, [record](DISCRETE_PART_2026_12_24.md).
4. An independent reading of section 3 is no longer needed for existence.
5. **Next target: the spectrum of `H` on rotation-invariant states is `[0, ∞)`.** Work moved to its [own folder](../invariant-spectrum-20261225/README.md) on 2026-12-25; the construction found there is simpler than the outline below, which is kept as scoping. A zero-energy state is rotation invariant (ZMI1, Q) and orthogonal to `K` (CLA7, Q), so this is the sector that matters for Track 1. CLA6 and CLA7 do not decide it: their approximate eigenvectors have no fixed rotation type.
   - *Expected answer.* `S ⊗ R` contains a rotation-invariant vector only for `R` = 44, 84 or 128. Of these only 44 = `(2,0,0,0)` has the form `(ℓ,0,0,0)`, and `ℓ = 2` is even. So one scattering channel is expected. The same count from the valley: at direction `n` the light fermions must be in a state of `S` invariant under the
     SO(8) fixing `n`; 44 has one such state, 84 and 128 have none.
   - *What it would mean.* There would be no gap above zero even among rotation-invariant states, so no argument for Track 1 could assume one. It would not decide whether zero is an eigenvalue.
   - *How one charge can still suffice.* No charge is rotation invariant, but it is enough to find a rotation-invariant `f` and a second function `g` with `Q_α f ≈ κg` and `Q_α g ≈ κf`. If `H − κ²` had a bounded inverse on invariant states, `f = (H − κ²)φ` with `φ` invariant, and `‖f‖² = ⟨Q_α f, Q_α φ⟩ − κ²⟨f, φ⟩` would be small compared with `‖f‖²`.
   - *Hard step.* The trial functions of CLA6 follow one matrix direction. Averaging them over rotations loses more norm than the error gains. The new ones must follow the leading direction of `x` in both space and colour, so the pointwise estimates of `ValleyCharge` to `ValleyScaling` have to be redone.
