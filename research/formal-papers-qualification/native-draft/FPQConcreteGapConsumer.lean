import FPQConcreteGap
import FPQGapConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQConcreteGapConsumer
open FPQMatrixCarrier FPQGammaFrame FPQConcreteGap

/-- One reconstructed polar frame works for all unit directions and all
interpolation times. Symmetry is inherited from the input, and the gap
constant is independent of both direction and interpolation time. -/
theorem exists_uniform_gamma_gap
    (N : E →L[ℝ] F) (A : E →L[ℝ] E) {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 ≤ δ) (he : δ ≤ m / 7)
    (hA : A.adjoint = A)
    (ha : ∀ u : E, ‖u‖ = 1 → m ≤ ⟪u, A u⟫_ℝ)
    (hE : ‖N - frame.comp A‖ ≤ δ)
    (hs : ∀ u : E, (matrixOf (N u)).IsSymm) :
    ∃ (B : E →L[ℝ] E) (Q : E →L[ℝ] F),
      B.adjoint = B ∧ (∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ) ∧
      B.comp B = N.adjoint.comp N ∧ Isometry Q ∧ Q.comp B = N ∧
      ‖Q - frame‖ < 1 / 4 ∧ 0 < 1 - 4 * ‖Q - frame‖ ∧
      (∀ u : E, (matrixOf (Q u)).IsSymm) ∧
      (∀ u : E, ‖u‖ = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        let H := realization (frame u) + t • (realization (Q u) - realization (frame u))
        H.adjoint = H ∧
        (∀ v : V, (1 - 4 * ‖Q - frame‖) * ‖v‖ ≤ ‖H v‖) ∧
        (∀ μ : ℝ, ∀ v : V, v ≠ 0 → H v = μ • v → 1 - 4 * ‖Q - frame‖ ≤ |μ|)) := by
  obtain ⟨B, Q, hB, hp, hsq, hQ, hEq, hquarter⟩ :=
    FPQPolarExistenceConsumer.exists_stable_polar_factorization
      frame N A hm hδ he frame_isometry hA ha hE
  have hN := FPQPolarExistence.injective_of_vector_lower N
    (show 0 < m - δ by linarith)
    (FPQPolarExistence.input_vector_lower frame N A frame_isometry ha hE)
  have hsym := polar_symmetry N Q B hN hEq hs
  refine ⟨B, Q, hB, hp, hsq, hQ, hEq, hquarter, by linarith, hsym, ?_⟩
  intro u hu t ht ht'
  dsimp
  have hL := FPQMatrixCarrierConsumer.concrete_readout_norm u hu
  have herr := (realization.comp (ContinuousLinearMap.apply ℝ F u)).le_of_opNorm_le hL (Q - frame)
  rw [map_sub] at herr
  change ‖realization (Q u) - realization (frame u)‖ ≤ 4 * ‖Q - frame‖ at herr
  have hl := FPQGap.interpolation_vector_lower (realization (frame u)) (realization (Q u))
    (reference_isometry u hu) herr ht ht'
  refine ⟨interpolation_selfadjoint (frame u) (Q u) (frame_matrix_symmetric u) (hsym u) t, hl, ?_⟩
  intro μ v hv hμ
  exact FPQGap.eigenvalue_abs_lower _ hl hv hμ

#print axioms FPQConcreteGapConsumer.exists_uniform_gamma_gap
end FPQConcreteGapConsumer
