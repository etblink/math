import FullSpectrum

/-! LOCAL CANDIDATE, not qualified. The real spectrum of the original paired SU(2) Hamiltonian, as an equivalence.

`main_theorem`: for real `E`, `H - E` has a bounded inverse defined on the whole physical space if and only if `E < 0`. So the spectrum is `[0, ∞)`. (`H` is self-adjoint, so non-real numbers are not in the spectrum.) -/
set_option autoImplicit false

namespace FCP.SpectrumIff
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2PhysicalDomainL6H5E8BC FCP.BFSSSU2PhysicalDomainL6H5E8BE

/-- `H - E` is bounded below by a positive constant and maps the domain of `H` onto the whole space. -/
def Regular {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (H : K →ₗ.[ℂ] K) (E : ℝ) : Prop :=
  ∃ c > 0, (∀ u : H.domain, c * ‖(u : K)‖ ≤ ‖H u - (E : ℂ) • (u : K)‖) ∧ ∀ y, ∃ u : H.domain, H u - (E : ℂ) • (u : K) = y

theorem regular_iff {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {H : K →ₗ.[ℂ] K} (hH : IsSelfAdjoint H) (hp : ∀ u : H.domain, 0 ≤ (inner ℂ (H u) (u : K)).re)
    (h : ∀ E : ℝ, 0 ≤ E → ∀ ε > 0, ∃ u : H.domain, ‖(u : K)‖ = 1 ∧ ‖H u - (E : ℂ) • (u : K)‖ < ε) (E : ℝ) : Regular H E ↔ E < 0 := by
  constructor
  · rintro ⟨c, hc, h1, -⟩
    by_contra hE
    obtain ⟨u, h2, h3⟩ := h E (not_lt.mp hE) c hc
    have h4 := h1 u
    rw [h2, mul_one] at h4
    exact absurd h3 (not_lt.mpr h4)
  · intro hE
    have h1 : ∀ u : H.domain, -E * ‖(u : K)‖ ≤ ‖H u - (E : ℂ) • (u : K)‖ := fun u => by
      by_cases h0 : ‖(u : K)‖ = 0
      · rw [h0, mul_zero]; exact norm_nonneg _
      have h2 : 0 < ‖(u : K)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h3 : (inner ℂ (H u - (E : ℂ) • (u : K)) (u : K)).re = (inner ℂ (H u) (u : K)).re - E * ‖(u : K)‖ ^ 2 := by
        rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
        norm_cast
      have h4 : (inner ℂ (H u - (E : ℂ) • (u : K)) (u : K)).re ≤ ‖H u - (E : ℂ) • (u : K)‖ * ‖(u : K)‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have h5 := hp u
      refine le_of_mul_le_mul_right ?_ h2
      calc -E * ‖(u : K)‖ * ‖(u : K)‖ = - (E * ‖(u : K)‖ ^ 2) := by ring
        _ ≤ _ := by rw [h3] at h4; linarith
    exact ⟨-E, by linarith, h1, FCP.ApproxSpectrum.surjective_of_bounded_below hH (by linarith) h1⟩

theorem smul_nonneg_form {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {S H : K →ₗ.[ℂ] K} (hS : ∀ u : S.domain, 0 ≤ RCLike.re (inner ℂ (S u) (u : K))) (hH : H = (1 / 16 : ℂ) • S) (u : H.domain) : 0 ≤ (inner ℂ (H u) (u : K)).re := by
  subst hH
  change 0 ≤ (inner ℂ ((1 / 16 : ℂ) • S u) (u : K)).re
  have h2 : (starRingEnd ℂ) (1 / 16) = ((1 / 16 : ℝ) : ℂ) := by rw [show (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  rw [inner_smul_left, h2, Complex.re_ofReal_mul]
  exact mul_nonneg (by norm_num) (hS u)

/-- What `FullSpectrum.main_theorem` gives, for any operator. -/
def Dense0 {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (H : K →ₗ.[ℂ] K) : Prop := ∀ E : ℝ, 0 ≤ E → ∀ ε > 0, ∃ u : H.domain, ‖(u : K)‖ = 1 ∧ ‖H u - (E : ℂ) • (u : K)‖ < ε

theorem regular_iff_of (M : AlgebraData 2) (G : M.GaugeData) (h : Dense0 (originalMinimalPhysicalNormalizedHamiltonian M G)) (E : ℝ) : Regular (originalMinimalPhysicalNormalizedHamiltonian M G) E ↔ E < 0 :=
  letI : CompleteSpace G.physicalSpace := G.physicalSpace_closed.isComplete.completeSpace_coe
  have a1 := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint M G
  have a2 := smul_nonneg_form (originalMinimalPhysicalHilbertChargeAdjointSquare_nonneg M G) (H := originalMinimalPhysicalNormalizedHamiltonian M G) rfl
  regular_iff a1 a2 h E

/-- **The real spectrum of the original paired SU(2) Hamiltonian is `[0, ∞)`.** -/
theorem main_theorem (E : ℝ) : Regular (originalMinimalPhysicalNormalizedHamiltonian FCP.BFSSSU2GaugeG1A.pairedAlgebraData FCP.BFSSSU2GaugeG4J.pairedGaugeData) E ↔ E < 0 :=
  regular_iff_of _ _ FCP.FullSpectrum.main_theorem E

#print axioms regular_iff
#print axioms main_theorem
end
end FCP.SpectrumIff
