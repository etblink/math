import FPQRectangular
import FPQPolarCore

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQRectangularConsumer
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Consume the actual isometries and the qualified Sylvester lower bound. -/
theorem tangential_residual_bound [FiniteDimensional ℝ E]
    (J Q : E →L[ℝ] F) (A B : E →L[ℝ] E) {a b : ℝ}
    (hJ : Isometry J) (hQ : Isometry Q)
    (hA : A.adjoint = A) (hB : B.adjoint = B)
    (ha : ∀ u : E, ‖u‖ = 1 → a ≤ ⟪u, A u⟫_ℝ)
    (hb : ∀ v : E, ‖v‖ = 1 → b ≤ ⟪v, B v⟫_ℝ) :
    (a + b) * ‖J.adjoint.comp Q - 1‖ ≤
      ‖J.adjoint.comp (Q.comp B - J.comp A) -
        (Q.comp B - J.comp A).adjoint.comp Q‖ := by
  have h := FPQPolarCore.sylvester_lower_bound A B (J.adjoint.comp Q - 1) ha hb
  rw [FPQRectangular.sylvester_residual J Q A B
    (J.isometry_iff_adjoint_comp_self.mp hJ) (Q.isometry_iff_adjoint_comp_self.mp hQ) hA hB] at h
  exact h

/-- Consume both the orthogonal decomposition and the qualified norm estimate. -/
theorem rectangular_component_bound
    (J Q : E →L[ℝ] F) {c d : ℝ} (hJ : Isometry J)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hL : ‖J.comp (J.adjoint.comp Q - 1)‖ ≤ c)
    (hR : ‖(1 - J.comp J.adjoint).comp Q‖ ≤ d) :
    ‖Q - J‖ ≤ Real.sqrt (c ^ 2 + d ^ 2) := by
  have horth (v : E) :
      ⟪(J.comp (J.adjoint.comp Q - 1)) v, ((1 - J.comp J.adjoint).comp Q) v⟫_ℝ = 0 := by
    exact FPQRectangular.components_orthogonal J Q (J.isometry_iff_adjoint_comp_self.mp hJ) v
  have h := FPQPolarCore.orthogonal_sum_bound _ _ hc hd hL hR horth
  rw [FPQRectangular.components_sum J Q] at h
  exact h

#print axioms FPQRectangularConsumer.tangential_residual_bound
#print axioms FPQRectangularConsumer.rectangular_component_bound
end FPQRectangularConsumer
