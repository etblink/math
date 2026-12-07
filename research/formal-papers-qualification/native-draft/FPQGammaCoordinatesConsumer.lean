import FPQGammaCoordinates
import FPQMatrixCarrierConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQGammaCoordinatesConsumer
open FPQMatrixCarrier FPQGammaCoordinates

/-- Each realized normalized generator has the exact original real matrix entries. -/
theorem gamma_realization_column (a : Fin 9) (i j : Fin 16) :
    (realization (gammaCoords a) (EuclideanSpace.basisFun (Fin 16) ℝ j)) i =
      gammaMatrix a i j := by
  rw [realization_column]
  change matrixOf (gammaCoords a) i j = _
  rw [matrixOf_gamma]

/-- The normalized generator family has the exact unit Gram matrix. -/
theorem gamma_realized_gram (a b : Fin 9) :
    ⟪gammaCoords a, gammaCoords b⟫_ℝ = if a = b then 1 else 0 :=
  (orthonormal_iff_ite.mp gamma_coords_orthonormal) a b

#print axioms FPQGammaCoordinatesConsumer.gamma_realization_column
#print axioms FPQGammaCoordinatesConsumer.gamma_realized_gram
end FPQGammaCoordinatesConsumer
