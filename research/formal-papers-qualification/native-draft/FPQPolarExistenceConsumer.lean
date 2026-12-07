import FPQPolarExistence
import FPQPositiveFactorConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQPolarExistenceConsumer
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Construct the actual perturbed polar factors and prove the strict stability bound. -/
theorem exists_stable_polar_factorization [FiniteDimensional ℝ E]
    (J N : E →L[ℝ] F) (A : E →L[ℝ] E) {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 ≤ δ) (he : δ ≤ m / 7)
    (hJ : Isometry J) (hA : A.adjoint = A)
    (ha : ∀ u : E, ‖u‖ = 1 → m ≤ ⟪u, A u⟫_ℝ)
    (hE : ‖N - J.comp A‖ ≤ δ) :
    ∃ (B : E →L[ℝ] E) (Q : E →L[ℝ] F),
      B.adjoint = B ∧ (∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ) ∧
      B.comp B = N.adjoint.comp N ∧ Isometry Q ∧ Q.comp B = N ∧
      ‖Q - J‖ < 1 / 4 := by
  obtain ⟨hbpos, _, _, _⟩ := FPQPolarThreshold.threshold_ratios hm he
  have hN := FPQPolarExistence.injective_of_vector_lower N hbpos
    (FPQPolarExistence.input_vector_lower J N A hJ ha hE)
  obtain ⟨B, hB, hpos, hsq, hn⟩ := FPQPositiveSqrtConsumer.gram_square_root N
  obtain ⟨Q, hQ, hEq⟩ := FPQPolarExistence.exists_polar_isometry N B hN hn
  have hErr : ‖Q.comp B - J.comp A‖ ≤ δ := by rw [hEq]; exact hE
  exact ⟨B, Q, hB, hpos, hsq, hQ, hEq,
    FPQPositiveFactorConsumer.strict_quarter_of_positive_factor J Q A B hm hδ he
      hJ hQ hA hB ha hpos hErr⟩

#print axioms FPQPolarExistenceConsumer.exists_stable_polar_factorization
end FPQPolarExistenceConsumer
