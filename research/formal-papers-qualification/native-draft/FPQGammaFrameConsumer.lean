import FPQGammaFrame
import FPQGammaCoordinatesConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct BigOperators

namespace FPQGammaFrameConsumer
open FPQMatrixCarrier FPQGammaCoordinates FPQGammaFrame

/-- Exact action of the reconstructed reference frame on standard columns. -/
theorem frame_column (u : E) (i j : Fin 16) :
    (realization (frame u) (EuclideanSpace.basisFun (Fin 16) ℝ j)) i =
      ∑ a, u a * gammaMatrix a i j := by
  rw [realization_column]
  change matrixOf (frame u) i j = _
  rw [frame_matrix]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem frame_adjoint_comp_self : frame.adjoint.comp frame = 1 :=
  frame.isometry_iff_adjoint_comp_self.mp frame_isometry

#print axioms FPQGammaFrameConsumer.frame_column
#print axioms FPQGammaFrameConsumer.frame_adjoint_comp_self
end FPQGammaFrameConsumer
