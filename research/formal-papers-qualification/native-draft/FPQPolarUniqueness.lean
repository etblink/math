import FPQPolarExistence
import FPQPolarConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQPolarUniqueness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive square-root uniqueness in the strictly coercive regime, without commutativity. -/
theorem square_root_unique [CompleteSpace E] [FiniteDimensional ℝ E]
    (A B : E →L[ℝ] E) {m : ℝ} (hm : 0 < m)
    (ha : ∀ u : E, ‖u‖ = 1 → m ≤ ⟪u, A u⟫_ℝ)
    (hb : ∀ v : E, 0 ≤ ⟪v, B v⟫_ℝ)
    (hsq : A.comp A = B.comp B) : A = B := by
  have hzero : A.comp (A - B) + (A - B).comp B = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have h := congrArg (fun T : E →L[ℝ] E => T x) hsq
    change A (A x) = B (B x) at h
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub,
      zero_apply, h]
    abel
  have h := FPQPolarConsumer.sylvester_kernel_trivial A B (A - B)
    (a := m) (b := 0) (by simpa using hm) ha (fun v _ => hb v) hzero
  exact sub_eq_zero.mp h

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Right cancellation by an injective endomorphism in finite dimension. -/
theorem polar_isometry_unique [FiniteDimensional ℝ E]
    (Q R : E →L[ℝ] F) (B : E →L[ℝ] E)
    (hB : Function.Injective B) (hEq : Q.comp B = R.comp B) : Q = R := by
  have hs : Function.Surjective B := (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hB
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := hs x
  have h := congrArg (fun T : E →L[ℝ] F => T y) hEq
  exact h

#print axioms FPQPolarUniqueness.square_root_unique
#print axioms FPQPolarUniqueness.polar_isometry_unique
end FPQPolarUniqueness
