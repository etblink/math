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
  obtain ⟨hbpos, habpos, hperp, htan⟩ := FPQPolarThreshold.threshold_ratios hm he
  have hL := (FPQRectangularNormConsumer.tangential_component_bound
    J Q A B habpos hJ hQ hA hB ha hb hE).trans htan
  have hR := (FPQRectangularNormConsumer.perpendicular_component_bound
    J Q A B hbpos hδ hJ hB hb hE).trans hperp
  have horth (v : E) :
      ⟪((1 - J.comp J.adjoint).comp Q) v, (J.comp (J.adjoint.comp Q - 1)) v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact FPQRectangular.components_orthogonal J Q
      (J.isometry_iff_adjoint_comp_self.mp hJ) v
  have h := FPQPolarConsumer.strict_quarter_of_components
    ((1 - J.comp J.adjoint).comp Q) (J.comp (J.adjoint.comp Q - 1)) hR hL horth
  have hsum : (1 - J.comp J.adjoint).comp Q + J.comp (J.adjoint.comp Q - 1) =
      Q - J := (add_comm _ _).trans (FPQRectangular.components_sum J Q)
  rw [hsum] at h
  exact h

#print axioms FPQPolarThresholdConsumer.strict_quarter_at_one_seventh
end FPQPolarThresholdConsumer
