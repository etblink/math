import FPQCliffordSquare
import FPQGammaFrameConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQCliffordSquareConsumer
open FPQMatrixCarrier FPQGammaFrame FPQCliffordSquare

theorem unit_reference_matrix_involution (u : E) (hu : ‖u‖ = 1) :
    (matrixOf (frame u)).IsSymm ∧
      matrixOf (frame u) * matrixOf (frame u) = 1 := by
  refine ⟨frame_matrix_symmetric u, ?_⟩
  rw [frame_square, hu]
  simp

#print axioms FPQCliffordSquareConsumer.unit_reference_matrix_involution
end FPQCliffordSquareConsumer
