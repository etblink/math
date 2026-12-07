import FPQMatrixCarrier
import FPQReadoutNormConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQMatrixCarrierConsumer
open FPQMatrixCarrier

theorem concrete_realization_norm : ‖realization‖ ≤ 4 :=
  FPQReadoutNorm.realization_norm_le_four (EuclideanSpace.basisFun (Fin 16) ℝ)
    realization normalized_column_sum

theorem concrete_readout_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (hu : ‖u‖ = 1) :
    ‖realization.comp (ContinuousLinearMap.apply ℝ F u)‖ ≤ 4 :=
  FPQReadoutNorm.readout_norm_le_four (EuclideanSpace.basisFun (Fin 16) ℝ)
    realization normalized_column_sum u hu

#print axioms FPQMatrixCarrierConsumer.concrete_realization_norm
#print axioms FPQMatrixCarrierConsumer.concrete_readout_norm
end FPQMatrixCarrierConsumer
