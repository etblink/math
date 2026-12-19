import BFSSFixed52CovarianceMoments

/-! FIXED52 W2 step 4 (owner option B, refinement 1): existence and uniqueness of the
normalized polynomial moment functional with a given covariance recursion, and explicit
elimination of the existential square root.

`IsMomentFunctional S F`: `F` is additive, scales constants, has `F 1 = 1` and satisfies
`F (X k * P) = 1/2 * ∑ l, S k l * F (pderiv l P)`.
* `IsMomentFunctional.unique`: at most one such `F` for each `S`.
* `exists_moment`: for positive definite `K` one exists with `S = block K⁻¹`.
* `sqrt_elimination`: every square root `B` with `Bᵀ * B = block K` gives that same functional.
* `gaussian_polynomial_integral`, `weighted_moment_reduction`: the Gaussian integrals of
  `matrix_moment` and `weighted_reduction` restated with any moment functional for `K⁻¹`,
  with no square root anywhere. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace FCP.BFSSFixed52MomentUniqueness
open MeasureTheory MvPolynomial
open scoped Matrix
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52Stein FCP.BFSSFixed52CorrelatedStein FCP.BFSSFixed52CovarianceMoments

/-- A normalized polynomial moment functional with covariance recursion matrix `S`. -/
structure IsMomentFunctional (S : Matrix Index Index ℝ) (F : Poly → ℝ) : Prop where
  add : ∀ P Q, F (P + Q) = F P + F Q
  C_mul : ∀ c P, F (C c * P) = c * F P
  one : F 1 = 1
  step : ∀ k P, F (X k * P) = 1 / 2 * ∑ l, S k l * F (pderiv l P)

theorem eq_on_monomial {S : Matrix Index Index ℝ} {F G : Poly → ℝ}
    (hF : IsMomentFunctional S F) (hG : IsMomentFunctional S G) :
    ∀ n : ℕ, ∀ d : Index →₀ ℕ, Finsupp.degree d ≤ n → ∀ c : ℝ,
      F (monomial d c) = G (monomial d c) := by
  intro n
  induction n with
  | zero =>
    intro d hd c
    have h0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.le_zero.mp hd)
    subst h0
    have hm : monomial (0 : Index →₀ ℕ) c = C c * 1 := by
      rw [mul_one]
      exact congrFun monomial_zero' c
    rw [hm, hF.C_mul, hG.C_mul, hF.one, hG.one]
  | succ n ih =>
    intro d hd c
    by_cases h0 : d = 0
    · subst h0
      exact ih 0 (by simp) c
    · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h0
        exact ⟨i, by simpa using hi⟩
      have hle : Finsupp.single i 1 ≤ d :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      have hd' : d = Finsupp.single i 1 + (d - Finsupp.single i 1) := by
        rw [add_comm, tsub_add_cancel_of_le hle]
      have hdeg : Finsupp.degree (d - Finsupp.single i 1) ≤ n := by
        have h := congrArg Finsupp.degree hd'
        rw [map_add, Finsupp.degree_single] at h
        omega
      have hmon : monomial d c = X i * monomial (d - Finsupp.single i 1) c := by
        conv_lhs => rw [hd']
        rw [X, monomial_mul_monomial, one_mul]
      rw [hmon, hF.step, hG.step]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pderiv_monomial]
      congr 1
      exact ih _ (le_trans (Finsupp.degree_mono tsub_le_self) hdeg) _

/-- Uniqueness: the covariance recursion and normalization determine the functional. -/
theorem IsMomentFunctional.unique {S : Matrix Index Index ℝ} {F G : Poly → ℝ}
    (hF : IsMomentFunctional S F) (hG : IsMomentFunctional S G) (P : Poly) : F P = G P := by
  refine MvPolynomial.induction_on' P ?_ ?_
  · intro d c
    exact eq_on_monomial hF hG _ d le_rfl c
  · intro p q hp hq
    rw [hF.add, hG.add, hp, hq]

theorem pull_C (T : Matrix Index Index ℝ) (c : ℝ) : pull T (C c) = C c := by
  simp [pull]

/-- The transported standard Gaussian functional is a moment functional for `block K⁻¹`. -/
theorem transported_isMoment {B : Matrix Index Index ℝ} {K : Mat} (hB : Bᵀ * B = block K) :
    IsMomentFunctional (block K⁻¹) (fun P => normalMoment (pull B⁻¹ P)) where
  add P Q := by
    rw [pull_add, normalMoment_add]
  C_mul c P := by
    rw [pull_mul, pull_C, normalMoment_C_mul]
  one := covariance_moment_one _
  step k P := by
    rw [correlated_stein, inv_mul_inv_transpose hB]

/-- Existence for every positive definite precision matrix. -/
theorem exists_moment {K : Mat} (hK : K.PosDef) : ∃ F, IsMomentFunctional (block K⁻¹) F := by
  obtain ⟨B, hB, -⟩ := block_factor hK
  exact ⟨_, transported_isMoment hB⟩

/-- Square-root elimination: any square root of `block K` yields the unique functional. -/
theorem sqrt_elimination {K : Mat} {B : Matrix Index Index ℝ} (hB : Bᵀ * B = block K)
    {F : Poly → ℝ} (hF : IsMomentFunctional (block K⁻¹) F) (P : Poly) :
    normalMoment (pull B⁻¹ P) = F P :=
  (transported_isMoment hB).unique hF P

/-- Polynomial Gaussian integral through any moment functional for `K⁻¹`. -/
theorem gaussian_polynomial_integral {K : Mat} (hK : K.PosDef) {F : Poly → ℝ}
    (hF : IsMomentFunctional (block K⁻¹) F) (P : Poly) :
    (∫ x : Boson, eval x.ofLp P * Real.exp (-quad K x.ofLp)) =
      F P * ((√Real.pi) ^ 27 / (√K.det) ^ 9) := by
  obtain ⟨B, hB, -, hm⟩ := matrix_moment hK
  rw [hm P, sqrt_elimination hB hF]

/-- Orientation-averaged weighted integrals through moment functionals, square-root free. -/
theorem weighted_moment_reduction {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c)
    {F : Pair → Poly → ℝ} (hF : ∀ z, IsMomentFunctional (block (pairMatrix a b c z)⁻¹) (F z))
    (P : Weight) :
    (∫ x, ∫ z, weighted P a b c z x ∂law.prod law) =
      ∫ z, F z (specialize P z) * ((√Real.pi) ^ 27 / (√(pairMatrix a b c z).det) ^ 9)
        ∂law.prod law := by
  obtain ⟨B, hB, h⟩ := weighted_reduction hb ha hc
  rw [h P]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [sqrt_elimination (hB z).1 (hF z)]

#print axioms eq_on_monomial
#print axioms IsMomentFunctional.unique
#print axioms transported_isMoment
#print axioms exists_moment
#print axioms sqrt_elimination
#print axioms gaussian_polynomial_integral
#print axioms weighted_moment_reduction

end FCP.BFSSFixed52MomentUniqueness
end
