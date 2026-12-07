import FPQGap
import FPQPolarExistenceConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQGapConsumer
variable {E F V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The constructed polar frame produces a gapped interpolation for any bounded readout. -/
theorem exists_gapped_polar_interpolation [FiniteDimensional ℝ E]
    (J N : E →L[ℝ] F) (A : E →L[ℝ] E)
    (L : (E →L[ℝ] F) →L[ℝ] (V →L[ℝ] V)) {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 ≤ δ) (he : δ ≤ m / 7)
    (hJ : Isometry J) (hA : A.adjoint = A)
    (ha : ∀ u : E, ‖u‖ = 1 → m ≤ ⟪u, A u⟫_ℝ)
    (hE : ‖N - J.comp A‖ ≤ δ)
    (hL : ‖L‖ ≤ 4) (hH : Isometry (L J)) :
    ∃ (B : E →L[ℝ] E) (Q : E →L[ℝ] F),
      B.adjoint = B ∧ (∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ) ∧
      B.comp B = N.adjoint.comp N ∧ Isometry Q ∧ Q.comp B = N ∧
      ‖Q - J‖ < 1 / 4 ∧ 0 < 1 - 4 * ‖Q - J‖ ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v : V,
        (1 - 4 * ‖Q - J‖) * ‖v‖ ≤ ‖(L J + t • (L Q - L J)) v‖) := by
  obtain ⟨B, Q, hB, hp, hs, hQ, hEq, hquarter⟩ :=
    FPQPolarExistenceConsumer.exists_stable_polar_factorization J N A hm hδ he hJ hA ha hE
  have hread := L.le_of_opNorm_le hL (Q - J)
  rw [map_sub] at hread
  refine ⟨B, Q, hB, hp, hs, hQ, hEq, hquarter, by linarith, ?_⟩
  intro t ht ht' v
  exact FPQGap.interpolation_vector_lower (L J) (L Q) hH hread ht ht' v

#print axioms FPQGapConsumer.exists_gapped_polar_interpolation
end FPQGapConsumer
