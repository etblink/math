import FPQPositiveSqrtConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQPolarExistence
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A lower bound for the rectangular input follows from its distance to the original factorization. -/
theorem input_vector_lower
    (J N : E →L[ℝ] F) (A : E →L[ℝ] E) {m δ : ℝ}
    (hJ : Isometry J)
    (ha : ∀ u : E, ‖u‖ = 1 → m ≤ ⟪u, A u⟫_ℝ)
    (hE : ‖N - J.comp A‖ ≤ δ) (v : E) :
    (m - δ) * ‖v‖ ≤ ‖N v‖ := by
  have hj : ‖J (A v)‖ = ‖A v‖ := by
    simpa [dist_eq_norm] using hJ.dist_eq (A v) 0
  have h₁ := FPQRectangularNorm.coercive_vector_lower A ha v
  have h₂ := (N - J.comp A).le_of_opNorm_le hE v
  change ‖N v - J (A v)‖ ≤ δ * ‖v‖ at h₂
  have h₃ := norm_sub_le (N v) (N v - J (A v))
  rw [sub_sub_cancel, hj] at h₃
  rw [sub_mul]
  linarith

/-- Construct a rectangular polar factor from a Gram root with matching norms and injective input. -/
theorem exists_polar_isometry [FiniteDimensional ℝ E]
    (N : E →L[ℝ] F) (B : E →L[ℝ] E)
    (hN : Function.Injective N) (hn : ∀ x : E, ‖B x‖ = ‖N x‖) :
    ∃ Q : E →L[ℝ] F, Isometry Q ∧ Q.comp B = N := by
  have hBi : Function.Injective B := by
    intro x y hxy
    have hzero : B (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h := hn (x - y)
    rw [hzero, norm_zero, eq_comm, norm_eq_zero] at h
    have h' : N (x - y) = N 0 := by simpa using h
    exact sub_eq_zero.mp (hN h')
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective B.toLinearMap
    ⟨hBi, LinearMap.injective_iff_surjective.mp hBi⟩
  have he (x : E) : e x = B x := rfl
  let D : E →L[ℝ] E := e.symm.toLinearMap.toContinuousLinearMap
  have hD (x : E) : D x = e.symm x := rfl
  let Q : E →L[ℝ] F := N.comp D
  refine ⟨Q, ?_, ?_⟩
  · apply (AddMonoidHomClass.isometry_iff_norm Q).2
    intro x
    change ‖N (D x)‖ = ‖x‖
    rw [← hn, hD, ← he, e.apply_symm_apply]
  · apply ContinuousLinearMap.ext
    intro x
    change N (D (B x)) = N x
    rw [hD, ← he, e.symm_apply_apply]

/-- Positive norm lower bounds imply injectivity. -/
theorem injective_of_vector_lower (N : E →L[ℝ] F) {c : ℝ}
    (hc : 0 < c) (h : ∀ x : E, c * ‖x‖ ≤ ‖N x‖) : Function.Injective N := by
  intro x y hxy
  have hzero : N (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h₁ := h (x - y)
  rw [hzero, norm_zero] at h₁
  have h₂ : ‖x - y‖ = 0 := by
    by_contra hz
    exact (not_lt_of_ge h₁) (mul_pos hc (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)))
  exact sub_eq_zero.mp (norm_eq_zero.mp h₂)

#print axioms FPQPolarExistence.input_vector_lower
#print axioms FPQPolarExistence.exists_polar_isometry
#print axioms FPQPolarExistence.injective_of_vector_lower
end FPQPolarExistence
