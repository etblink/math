import FPQPolarUniqueness
import FPQPolarExistenceConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQPolarUniquenessConsumer
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Uniqueness for positive Gram roots and isometric factorizations of coercive input. -/
theorem polar_factors_unique [FiniteDimensional ℝ E]
    (N Q R : E →L[ℝ] F) (B C : E →L[ℝ] E) {m : ℝ}
    (hm : 0 < m) (hN : ∀ x : E, m * ‖x‖ ≤ ‖N x‖)
    (hB : B.adjoint = B) (hposB : ∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ)
    (hposC : ∀ x : E, 0 ≤ ⟪x, C x⟫_ℝ)
    (hsq : B.comp B = C.comp C)
    (hQ : Isometry Q) (hBQ : Q.comp B = N) (hCR : R.comp C = N) :
    B = C ∧ Q = R := by
  have hv (x : E) : m * ‖x‖ ≤ ‖B x‖ := by
    have h := congrArg (fun T : E →L[ℝ] F => T x) hBQ
    change Q (B x) = N x at h
    have hn : ‖Q (B x)‖ = ‖B x‖ := by
      simpa [dist_eq_norm] using hQ.dist_eq (B x) 0
    rw [h] at hn
    exact (hN x).trans_eq hn
  have hb (x : E) (hx : ‖x‖ = 1) : m ≤ ⟪x, B x⟫_ℝ := by
    have h := FPQPositiveFactor.quadratic_lower_of_positive_vector_lower B hB hposB hv x
    simpa [hx] using h
  have hBC := FPQPolarUniqueness.square_root_unique B C hm hb hposC hsq
  have hi := FPQPolarExistence.injective_of_vector_lower B hm hv
  refine ⟨hBC, FPQPolarUniqueness.polar_isometry_unique Q R B hi ?_⟩
  rw [hBQ, hBC]
  exact hCR.symm

#print axioms FPQPolarUniquenessConsumer.polar_factors_unique
end FPQPolarUniquenessConsumer
