import FPQPolarThreshold
import FPQPolarConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQPolarThresholdConsumer
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The strict quarter estimate, conditional on the perturbed quadratic lower bound. -/
theorem strict_quarter_at_one_seventh [FiniteDimensional ℝ E]
    (J Q : E →L[ℝ] F) (A B : E →L[ℝ] E) {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 ≤ δ) (he : δ ≤ m / 7)
    (hJ : Isometry J) (hQ : Isometry Q)
    (hA : A.adjoint = A) (hB : B.adjoint = B)
    (ha : ∀ u : E, ‖u‖ = 1 → m ≤ ⟪u, A u⟫_ℝ)
    (hb : ∀ u : E, ‖u‖ = 1 → m - δ ≤ ⟪u, B u⟫_ℝ)
    (hE : ‖Q.comp B - J.comp A‖ ≤ δ) :
    ‖Q - J‖ < 1 / 4 := by
  obtain ⟨hbpos, habpos, hperp, htan⟩ := FPQPolarThreshold.threshold_ratios hm hδ he
  have hL := (FPQRectangularNormConsumer.tangential_component_bound
    J Q A B habpos hJ hQ hA hB ha hb hE).trans htan
  have hR := (FPQRectangularNormConsumer.perpendicular_component_bound
    J Q A B hbpos hδ hJ hB hb hE).trans hperp
  have h := FPQRectangularConsumer.rectangular_component_bound J Q hJ
    (show (0 : ℝ) ≤ 2 / 13 by norm_num) (show (0 : ℝ) ≤ 1 / 6 by norm_num) hL hR
  have hs : Real.sqrt ((2 / 13 : ℝ) ^ 2 + (1 / 6 : ℝ) ^ 2) < 1 / 4 := by
    have hp := FPQPolarCore.polar_gap_constant
    have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (2 / 13 : ℝ)) (sq_nonneg (1 / 6 : ℝ)))
    by_contra! hn
    have hh := (sq_le_sq₀ (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      (Real.sqrt_nonneg _)).2 hn
    rw [hsq] at hh
    norm_num at hp hh
  exact h.trans_lt hs

#print axioms FPQPolarThresholdConsumer.strict_quarter_at_one_seventh
end FPQPolarThresholdConsumer
