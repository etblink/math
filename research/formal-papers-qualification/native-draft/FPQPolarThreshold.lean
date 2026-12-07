import FPQRectangularNorm
import FPQRectangularNormConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQPolarThreshold
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The perturbation controls the vector lower bound of the supplied factor. -/
theorem perturbed_factor_vector_lower
    (J Q : E →L[ℝ] F) (A B : E →L[ℝ] E) {m δ : ℝ}
    (hJ : Isometry J) (hQ : Isometry Q)
    (ha : ∀ u : E, ‖u‖ = 1 → m ≤ ⟪u, A u⟫_ℝ)
    (hE : ‖Q.comp B - J.comp A‖ ≤ δ) (v : E) :
    (m - δ) * ‖v‖ ≤ ‖B v‖ := by
  have hj : ‖J (A v)‖ = ‖A v‖ := by
    simpa [dist_eq_norm] using hJ.dist_eq (A v) 0
  have hq : ‖Q (B v)‖ = ‖B v‖ := by
    simpa [dist_eq_norm] using hQ.dist_eq (B v) 0
  have h₁ := FPQRectangularNorm.coercive_vector_lower A ha v
  have h₂ := (Q.comp B - J.comp A).le_of_opNorm_le hE v
  change ‖Q (B v) - J (A v)‖ ≤ δ * ‖v‖ at h₂
  have h₃ : ‖J (A v)‖ ≤ ‖Q (B v)‖ + ‖Q (B v) - J (A v)‖ := by
    have h := norm_sub_le (Q (B v)) (Q (B v) - J (A v))
    rw [sub_sub_cancel] at h
    exact h
  rw [hj, hq] at h₃
  rw [sub_mul]
  linarith

/-- Exact dimensionless constants at the error threshold. -/
theorem threshold_ratios {m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ)
    (he : δ ≤ m / 7) :
    0 < m - δ ∧ 0 < m + (m - δ) ∧
      δ / (m - δ) ≤ 1 / 6 ∧
      2 * δ / (m + (m - δ)) ≤ 2 / 13 := by
  have hb : 0 < m - δ := by linarith
  have hab : 0 < m + (m - δ) := by linarith
  refine ⟨hb, hab, ?_, ?_⟩
  · apply (div_le_iff₀ hb).2
    linarith
  · apply (div_le_iff₀ hab).2
    linarith

#print axioms FPQPolarThreshold.perturbed_factor_vector_lower
#print axioms FPQPolarThreshold.threshold_ratios
end FPQPolarThreshold
