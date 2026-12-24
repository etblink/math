import ValleyBound
import OAI.MathematicalPhysics.BFSS.PotentialBounds

/-! LOCAL CANDIDATE, not qualified. The original form on functions supported in one colour cone.

`x = u(x) ⊗ n + y(x)` with `y` orthogonal to `n` in colour. If `f` vanishes outside the cone `|y| ≤ η |u|`, then
`(√2 (N - 2) - K η) ∫ |u| |f|² ≤ q(f)`, where `K` is the qualified linear growth constant of the original fermion field; its value does not
matter. For `N ≥ 3` the bracket is positive once `η` is small, the same `η` for all rotation types. The partition into cones, its gradient
error and the region outside all cones are not treated here: this is not Claim A. -/
set_option autoImplicit false

namespace FCP.CellBound
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.SliceTypeBound FCP.FrameField FCP.ValleyForm FCP.ValleyBound

/-- The massless field, written out: linear in `x`. -/
theorem field_formula {N : ℕ} (M : AlgebraData N) (x : Boson N) (z : Fermion N) : M.deformedFermionField 1 0 x z =
    ∑ p : FrequencyIndex N, ∑ q : FrequencyIndex N, (-Complex.I / 2 *
      ((∑ j : SpaceIndex, ∑ C : ColorIndex N, M.structureConstant q.2 p.2 C * x (j, C) * M.gamma j p.1 q.1 : ℝ) : ℂ)) •
        M.theta p.1 p.2 (M.theta q.1 q.2 z) := by
  have hf := congrArg (fun T : Fermion N →L[ℝ] Fermion N => T z) (M.deformedFermionField_bracket x)
  rw [← M.frequency_bracket_contraction] at hf
  have ev : ∀ (c : ℂ) (K : FrequencyIndex N → FrequencyIndex N → ℂ) (T : FrequencyIndex N → FrequencyIndex N → (Fermion N →L[ℂ] Fermion N)),
      ((c • ∑ p, ∑ q, K p q • T p q).restrictScalars ℝ) z = ∑ p, ∑ q, (c * K p q) • T p q z := fun c K T => by
    change (c • ∑ p, ∑ q, K p q • T p q) z = _
    simp only [_root_.smul_apply, _root_.sum_apply, Finset.smul_sum, smul_smul]
  exact hf.trans (ev _ _ _)

theorem field_sub {N : ℕ} (M : AlgebraData N) (x x' : Boson N) (z : Fermion N) :
    M.deformedFermionField 1 0 (x - x') z = M.deformedFermionField 1 0 x z - M.deformedFermionField 1 0 x' z := by
  rw [field_formula, field_formula, field_formula, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : (∑ j : SpaceIndex, ∑ C : ColorIndex N, M.structureConstant q.2 p.2 C * (x - x') (j, C) * M.gamma j p.1 q.1) =
      (∑ j : SpaceIndex, ∑ C : ColorIndex N, M.structureConstant q.2 p.2 C * x (j, C) * M.gamma j p.1 q.1) -
        ∑ j : SpaceIndex, ∑ C : ColorIndex N, M.structureConstant q.2 p.2 C * x' (j, C) * M.gamma j p.1 q.1 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [PiLp.sub_apply]; ring
  rw [e, Complex.ofReal_sub, mul_sub, sub_smul]

/-- Growth constant of the original paired SU(2) field. -/
def K : ℝ := FCP.BFSSSU2GaugeG1A.pairedAlgebraData.fermionGrowthConstant

theorem K_nonneg : 0 ≤ K := FCP.BFSSSU2GaugeG1A.pairedAlgebraData.fermionGrowthConstant_nonneg

/-- The two fermion terms differ by at most `K |y| |f|²`. -/
theorem field_difference (n : Fin 3 → ℝ) (f : SmoothCore 2) (x : Boson 2) :
    -(K * ‖x - valley 1 (along n x) n‖) * ‖f x‖ ^ 2 ≤ fieldFull f x - fieldAlong n f x := by
  have h := FCP.BFSSSU2GaugeG1A.pairedAlgebraData.deformedFermionField_inner_lower 1 0 (x - valley 1 (along n x) n) (f x)
  rw [field_sub, inner_sub_right, abs_one, abs_zero, one_mul, add_zero, ← reOf_fieldTest, ← reOf_fieldTest] at h
  exact h

variable {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * R.transpose = 1)
variable {X : Set (SmoothCore 2)} {o i a b a' b' : Fin 9} {N : ℝ}

include hR in
/-- **The bound in one cone.** -/
theorem cell_bound (hd : R.det = 1) (hX : HighestWeight X o i a b a' b' N) (c : Fin 3) (f : SmoothCore 2)
    (hf : f ∈ generated (rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData) (fun _ => True) X) (η : ℝ)
    (hcone : ∀ x, f x ≠ 0 → ‖x - valley 1 (along (R c) x) (R c)‖ ≤ η * ‖along (R c) x‖) :
    (Real.sqrt 2 * (N - 2) - K * η) * (∫ x, moment (R c) f x) ≤ FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm f := by
  have h1 := valley_bound hR hd hX c f hf
  have im := nice_volume (nice_moment (R c) f)
  have id := (nice_volume (nice_fieldFull f)).sub (nice_volume (nice_fieldAlong (R c) f))
  have h2 : ∫ x, -(K * η) * moment (R c) f x ≤ ∫ x, (fieldFull f x - fieldAlong (R c) f x) := by
    refine integral_mono (im.const_mul _) id fun x => ?_
    refine le_trans ?_ (field_difference (R c) f x)
    by_cases h0 : f x = 0
    · have h3 : ‖f x‖ ^ 2 = 0 := by rw [h0]; simp
      change -(K * η) * (‖along (R c) x‖ * ‖f x‖ ^ 2) ≤ _
      rw [h3]; simp
    · have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcone x h0) K_nonneg) (sq_nonneg ‖f x‖)
      change -(K * η) * (‖along (R c) x‖ * ‖f x‖ ^ 2) ≤ _
      linarith
  rw [integral_const_mul] at h2
  linarith

#print axioms field_sub
#print axioms cell_bound
end
end FCP.CellBound
