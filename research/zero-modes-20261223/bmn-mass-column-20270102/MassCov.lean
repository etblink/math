import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
namespace FCP.BMNMassCov
noncomputable section
open scoped BigOperators
variable {I A : Type*} [Fintype I] [DecidableEq I] [Ring A] [Algebra ℝ A]
def weightField (g : I → A) (w x : I → ℝ) : A := ∑ i, (w i * x i) • g i
def pullCoord (R : Matrix I I ℝ) (x : I → ℝ) (i : I) : ℝ := ∑ k, R k i * x k
omit [Ring A] [Algebra ℝ A] in
theorem weighted_rows (R : Matrix I I ℝ) (w : I → ℝ)
    (ho : R * R.transpose = 1) (hw : Commute R (Matrix.diagonal w)) (j k : I) :
    (∑ i, w i * R k i * R j i) = if j = k then w j else 0 := by
  have h : R * Matrix.diagonal w * R.transpose = Matrix.diagonal w := by
    rw [hw.eq, mul_assoc, ho, mul_one]
  have he := congrArg (fun Q : Matrix I I ℝ => Q j k) h
  rw [Matrix.mul_apply] at he
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply] at he
  calc
    _ = ∑ i, R j i * w i * R k i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := he
omit [Ring A] [Algebra ℝ A] in
theorem scalar_contract (R : Matrix I I ℝ) (w x : I → ℝ)
    (ho : R * R.transpose = 1) (hw : Commute R (Matrix.diagonal w)) (j : I) :
    (∑ i, (w i * pullCoord R x i) * R j i) = w j * x j := by
  unfold pullCoord
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, (∑ i, w i * R k i * R j i) * x k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp_rw [weighted_rows R w ho hw]
      simp
theorem weighted_contract (R : Matrix I I ℝ) (g : I → A) (w x : I → ℝ)
    (ho : R * R.transpose = 1) (hw : Commute R (Matrix.diagonal w)) :
    (∑ i, (w i * pullCoord R x i) • (∑ j, R j i • g j)) = weightField g w x := by
  simp only [Finset.smul_sum, smul_smul, weightField]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, scalar_contract R w x ho hw]
theorem mass_intertwine (R : Matrix I I ℝ) (g : I → A) (w x : I → ℝ) (S T : A)
    (ho : R * R.transpose = 1) (hw : Commute R (Matrix.diagonal w))
    (hg : ∀ i, S * g i = (∑ j, R j i • g j) * S) (ht : Commute S T) :
    S * weightField (fun i => g i * T) w (pullCoord R x) =
      weightField (fun i => g i * T) w x * S := by
  have hgt (i : I) : S * (g i * T) = (∑ j, R j i • (g j * T)) * S := by
    rw [← mul_assoc, hg, mul_assoc, ht.eq, ← mul_assoc, Finset.sum_mul]
    simp only [smul_mul_assoc]
  calc
    _ = ∑ i, (w i * pullCoord R x i) • (S * (g i * T)) := by
      unfold weightField
      simp only [Finset.mul_sum, mul_smul_comm]
    _ = ∑ i, (w i * pullCoord R x i) • ((∑ j, R j i • (g j * T)) * S) := by
      simp only [hgt]
    _ = (∑ i, (w i * pullCoord R x i) • (∑ j, R j i • (g j * T))) * S := by
      rw [Finset.sum_mul]
      simp only [smul_mul_assoc]
    _ = _ := congrArg (fun y : A => y * S) (weighted_contract R (fun i => g i * T) w x ho hw)
#print axioms weighted_rows
#print axioms scalar_contract
#print axioms weighted_contract
#print axioms mass_intertwine
end
end FCP.BMNMassCov
