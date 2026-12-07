import FPQGap
import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct BigOperators

namespace FPQReadoutNorm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

/-- The Hilbert-Schmidt column sum bounds the operator norm, via the adjoint and Parseval. -/
theorem opNorm_le_of_basis_sum {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ V) (T : V →L[ℝ] V) {c : ℝ}
    (hc : 0 ≤ c) (hs : ∑ i, ‖T (e i)‖ ^ 2 ≤ c ^ 2) :
    ‖T‖ ≤ c := by
  have hn : ‖T.adjoint‖ = ‖T‖ := LinearIsometryEquiv.norm_map _ T
  rw [← hn]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro v hv
  apply (sq_le_sq₀ (norm_nonneg _) hc).1
  calc
    ‖T.adjoint v‖ ^ 2 = ∑ i, ⟪e i, T.adjoint v⟫_ℝ ^ 2 :=
      (e.sum_sq_inner_right (T.adjoint v)).symm
    _ ≤ ∑ i, ‖T (e i)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [T.adjoint_inner_right]
      have h : |⟪T (e i), v⟫_ℝ| ≤ ‖T (e i)‖ := by
        simpa [hv] using abs_real_inner_le_norm (T (e i)) v
      have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h
      rw [sq_abs] at hsq
      exact hsq
    _ ≤ c ^ 2 := hs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The normalization by sixteen gives a factor four, not sixteen. -/
theorem realization_norm_le_four
    (e : OrthonormalBasis (Fin 16) ℝ V)
    (R : F →L[ℝ] (V →L[ℝ] V))
    (hHS : ∀ y : F, ∑ i, ‖R y (e i)‖ ^ 2 = 16 * ‖y‖ ^ 2) :
    ‖R‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  apply opNorm_le_of_basis_sum e (R y) (mul_nonneg (by norm_num) (norm_nonneg _))
  rw [hHS]
  ring_nf
  rfl

/-- Evaluation at a unit vector followed by the realization has norm at most four. -/
theorem readout_norm_le_four
    (e : OrthonormalBasis (Fin 16) ℝ V)
    (R : F →L[ℝ] (V →L[ℝ] V))
    (hHS : ∀ y : F, ∑ i, ‖R y (e i)‖ ^ 2 = 16 * ‖y‖ ^ 2)
    (u : E) (hu : ‖u‖ = 1) :
    ‖R.comp (ContinuousLinearMap.apply ℝ F u)‖ ≤ 4 := by
  have hR := realization_norm_le_four e R hHS
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro S
  change ‖R (S u)‖ ≤ 4 * ‖S‖
  calc
    ‖R (S u)‖ ≤ 4 * ‖S u‖ := R.le_of_opNorm_le hR _
    _ ≤ 4 * ‖S‖ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa [hu] using S.le_opNorm u

#print axioms FPQReadoutNorm.opNorm_le_of_basis_sum
#print axioms FPQReadoutNorm.realization_norm_le_four
#print axioms FPQReadoutNorm.readout_norm_le_four
end FPQReadoutNorm
