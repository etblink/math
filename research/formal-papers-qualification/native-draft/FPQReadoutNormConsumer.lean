import FPQReadoutNorm
import FPQGapConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct BigOperators

namespace FPQReadoutNormConsumer
variable {E F V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Apply the qualified polar gap theorem using normalized Hilbert-Schmidt geometry. -/
theorem exists_gapped_normalized_interpolation [FiniteDimensional ℝ E]
    (J N : E →L[ℝ] F) (A : E →L[ℝ] E)
    (e : OrthonormalBasis (Fin 16) ℝ V)
    (R : F →L[ℝ] (V →L[ℝ] V))
    (hHS : ∀ y : F, ∑ i, ‖R y (e i)‖ ^ 2 = 16 * ‖y‖ ^ 2)
    (u : E) (hu : ‖u‖ = 1) {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 ≤ δ) (he : δ ≤ m / 7)
    (hJ : Isometry J) (hA : A.adjoint = A)
    (ha : ∀ x : E, ‖x‖ = 1 → m ≤ ⟪x, A x⟫_ℝ)
    (hE : ‖N - J.comp A‖ ≤ δ)
    (hH : Isometry (R (J u))) :
    ∃ (B : E →L[ℝ] E) (Q : E →L[ℝ] F),
      B.adjoint = B ∧ (∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ) ∧
      B.comp B = N.adjoint.comp N ∧ Isometry Q ∧ Q.comp B = N ∧
      ‖Q - J‖ < 1 / 4 ∧ 0 < 1 - 4 * ‖Q - J‖ ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v : V,
        (1 - 4 * ‖Q - J‖) * ‖v‖ ≤
          ‖(R (J u) + t • (R (Q u) - R (J u))) v‖) := by
  let L := R.comp (ContinuousLinearMap.apply ℝ F u)
  have hL : ‖L‖ ≤ 4 := FPQReadoutNorm.readout_norm_le_four e R hHS u hu
  exact FPQGapConsumer.exists_gapped_polar_interpolation J N A L
    hm hδ he hJ hA ha hE hL hH

#print axioms FPQReadoutNormConsumer.exists_gapped_normalized_interpolation
end FPQReadoutNormConsumer
