import FPQPositiveFactor
import FPQPolarThresholdConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQPositiveFactorConsumer
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Replace the assumed perturbed quadratic lower bound by positivity of B. -/
theorem strict_quarter_of_positive_factor [FiniteDimensional ℝ E] [CompleteSpace F]
    (J Q : E →L[ℝ] F) (A B : E →L[ℝ] E) {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 ≤ δ) (he : δ ≤ m / 7)
    (hJ : Isometry J) (hQ : Isometry Q)
    (hA : A.adjoint = A) (hB : B.adjoint = B)
    (ha : ∀ u : E, ‖u‖ = 1 → m ≤ ⟪u, A u⟫_ℝ)
    (hpos : ∀ u : E, 0 ≤ ⟪u, B u⟫_ℝ)
    (hE : ‖Q.comp B - J.comp A‖ ≤ δ) :
    ‖Q - J‖ < 1 / 4 := by
  have hv := FPQPolarThreshold.perturbed_factor_vector_lower J Q A B hJ hQ ha hE
  have hb (u : E) (hu : ‖u‖ = 1) : m - δ ≤ ⟪u, B u⟫_ℝ := by
    have h := FPQPositiveFactor.quadratic_lower_of_positive_vector_lower B hB hpos hv u
    simpa [hu] using h
  exact FPQPolarThresholdConsumer.strict_quarter_at_one_seventh J Q A B hm hδ he
    hJ hQ hA hB ha hb hE

#print axioms FPQPositiveFactorConsumer.strict_quarter_of_positive_factor
end FPQPositiveFactorConsumer
