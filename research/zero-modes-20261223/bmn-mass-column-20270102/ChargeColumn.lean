import MassCov
namespace FCP.BMNMassCov
noncomputable section
open scoped BigOperators
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℝ A]
def column (B : Matrix I I ℝ) (q : I → A) (a : I) : A := ∑ b, B b a • q b
theorem column_product (S P : Matrix I I ℝ) (q : I → A) (a : I) :
    (∑ b, P b a • column S q b) = column (S * P) q a := by
  unfold column
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_smul, Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem charge_column (S P B : Matrix I I ℝ) (q : I → A) (U : A) (a : I)
    (h : S * P = B * S)
    (hq : ∀ b, U * q b = column S q b * U) :
    U * column P q a = (∑ n, S n a • column B q n) * U := by
  calc
    _ = ∑ b, P b a • (U * q b) := by
      unfold column
      simp only [Finset.mul_sum, mul_smul_comm]
    _ = (∑ b, P b a • column S q b) * U := by
      simp only [hq, Finset.sum_mul, smul_mul_assoc]
    _ = column (S * P) q a * U := by rw [column_product]
    _ = _ := by rw [h, column_product]
#print axioms column_product
#print axioms charge_column
end
end FCP.BMNMassCov
