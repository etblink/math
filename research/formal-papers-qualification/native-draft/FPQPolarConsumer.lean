import FPQPolarCore

/- Independent draft consumer; deliberately no BFSS or PaperLib import.
   Native execution and axiom reports pending. -/
set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQPolarConsumer
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Uniqueness for a homogeneous Sylvester equation, without commuting factors. -/
theorem sylvester_kernel_trivial (A B X : E →L[ℝ] E) {a b : ℝ}
    (hab : 0 < a + b)
    (hA : ∀ u : E, ‖u‖ = 1 → a ≤ ⟪u, A u⟫_ℝ)
    (hB : ∀ v : E, ‖v‖ = 1 → b ≤ ⟪v, B v⟫_ℝ)
    (hEq : A.comp X + X.comp B = 0) : X = 0 := by
  have h := FPQPolarCore.sylvester_lower_bound A B X hA hB
  rw [hEq, norm_zero] at h
  by_contra hX
  have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  exact (not_lt_of_ge h) (mul_pos hab hpos)

/-- The exact numeric FPQ-1E margin for an orthogonal decomposition. -/
theorem strict_quarter_of_components (L R : E →L[ℝ] F)
    (hL : ‖L‖ ≤ 1 / 6) (hR : ‖R‖ ≤ 2 / 13)
    (horth : ∀ v : E, ⟪L v, R v⟫_ℝ = 0) :
    ‖L + R‖ < 1 / 4 := by
  have h := FPQPolarCore.orthogonal_sum_bound L R
    (by norm_num : 0 ≤ (1 / 6 : ℝ)) (by norm_num : 0 ≤ (2 / 13 : ℝ)) hL hR horth
  have hC := FPQPolarCore.polar_gap_constant
  have hsq : Real.sqrt ((1 / 6 : ℝ)^2 + (2 / 13 : ℝ)^2) ^ 2 =
      (1 / 6 : ℝ)^2 + (2 / 13 : ℝ)^2 :=
    Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt ((1 / 6 : ℝ)^2 + (2 / 13 : ℝ)^2) < 1 / 4 := by
    by_contra! hn
    nlinarith [sq_nonneg (Real.sqrt ((1 / 6 : ℝ)^2 + (2 / 13 : ℝ)^2) - 1 / 4)]
  exact lt_of_le_of_lt h hs

#print axioms FPQPolarConsumer.sylvester_kernel_trivial
#print axioms FPQPolarConsumer.strict_quarter_of_components
end FPQPolarConsumer
