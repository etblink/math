import FPQPositiveSqrt
import FPQPositiveFactorConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQPositiveSqrtConsumer
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A Gram square root matches the pointwise norms of the rectangular input. -/
theorem gram_square_root [FiniteDimensional ℝ E] (N : E →L[ℝ] F) :
    ∃ B : E →L[ℝ] E, B.adjoint = B ∧ (∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ) ∧
      B.comp B = N.adjoint.comp N ∧ ∀ x : E, ‖B x‖ = ‖N x‖ := by
  obtain ⟨B, hpos, hsq⟩ := FPQPositiveSqrt.exists_positive_square_root
    (N.adjoint.comp N) (ContinuousLinearMap.isPositive_adjoint_comp_self N)
  have hB : B.adjoint = B := hpos.isSelfAdjoint
  refine ⟨B, hB, hpos.inner_nonneg_right, hsq, ?_⟩
  intro x
  have hh := congrArg (fun T : E →L[ℝ] E => T x) hsq
  change B (B x) = N.adjoint (N x) at hh
  have h : ‖B x‖ ^ 2 = ‖N x‖ ^ 2 := calc
    ‖B x‖ ^ 2 = ⟪B x, B x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪x, B (B x)⟫_ℝ := by rw [← B.adjoint_inner_right, hB]
    _ = ⟪x, N.adjoint (N x)⟫_ℝ := by rw [hh]
    _ = ‖N x‖ ^ 2 := by rw [N.adjoint_inner_right, real_inner_self_eq_norm_sq]
  exact le_antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.ge)

#print axioms FPQPositiveSqrtConsumer.gram_square_root
end FPQPositiveSqrtConsumer
