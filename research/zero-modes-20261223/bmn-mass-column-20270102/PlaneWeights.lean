import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic
namespace FCP.BMNMassCov
noncomputable section
open scoped Matrix.Norms.Operator
open Matrix NormedSpace
abbrev Axis := Fin 9
def weight (i : Axis) : ℝ := if i < 3 then 2 else -1
def plane : Matrix Axis Axis ℝ := Matrix.single 7 8 1 - Matrix.single 8 7 1
def rotation (t : ℝ) : Matrix Axis Axis ℝ := exp (t • plane)
theorem plane_skew : plane.transpose = -plane := by
  simp only [plane, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
theorem rotation_orthogonal (t : ℝ) : rotation t * (rotation t).transpose = 1 := by
  rw [rotation, ← Matrix.exp_transpose, Matrix.transpose_smul, plane_skew, smul_neg]
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • plane)).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]
theorem plane_weight_commute : Commute plane (Matrix.diagonal weight) := by
  show plane * Matrix.diagonal weight = Matrix.diagonal weight * plane
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : i = 7 ∧ j = 8
  · obtain ⟨rfl,rfl⟩ := h
    norm_num [plane, Matrix.single_apply, weight]
  · by_cases h' : i = 8 ∧ j = 7
    · obtain ⟨rfl,rfl⟩ := h'
      norm_num [plane, Matrix.single_apply, weight]
    · have hn : ¬ (7 = i ∧ 8 = j) := fun he => h ⟨he.1.symm, he.2.symm⟩
      have hn' : ¬ (8 = i ∧ 7 = j) := fun he => h' ⟨he.1.symm, he.2.symm⟩
      simp [plane, hn, hn']
theorem rotation_weight_commute (t : ℝ) : Commute (rotation t) (Matrix.diagonal weight) :=
  (plane_weight_commute.smul_left t).exp_left
set_option backward.isDefEq.respectTransparency false in
theorem rotation_fixed (t : ℝ) (k : Axis) (h7 : k ≠ 7) (h8 : k ≠ 8) (j : Axis) :
    rotation t j k = if j = k then 1 else 0 := by
  let P : Matrix Axis Axis ℝ := Matrix.single k k 1
  have hzero : plane * P = 0 := by
    unfold plane P
    rw [sub_mul, Matrix.single_mul_single_of_ne (1 : ℝ) 7 8 k h8.symm 1,
      Matrix.single_mul_single_of_ne (1 : ℝ) 8 7 k h7.symm 1, sub_zero]
  have h : SemiconjBy P (0 : Matrix Axis Axis ℝ) (t • plane) := by
    show P * 0 = (t • plane) * P
    rw [mul_zero, smul_mul_assoc, hzero, smul_zero]
  have h' : rotation t * P = P := by
    have he := h.exp_right
    change P * exp (0 : Matrix Axis Axis ℝ) = exp (t • plane) * P at he
    rw [NormedSpace.exp_zero, mul_one] at he
    exact he.symm
  have he := congrArg (fun C : Matrix Axis Axis ℝ => C j k) h'
  simpa [P, Matrix.mul_single_apply_same, Matrix.single_apply, eq_comm] using he
#print axioms plane_skew
#print axioms rotation_orthogonal
#print axioms plane_weight_commute
#print axioms rotation_weight_commute
#print axioms rotation_fixed
end
end FCP.BMNMassCov
