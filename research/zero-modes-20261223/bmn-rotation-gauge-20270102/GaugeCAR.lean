import GaugeContraction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace FCP.BMNGauge
noncomputable section
open scoped BigOperators
variable {C A : Type*} [Fintype C] [DecidableEq C] [Ring A] [Algebra ℝ A] [Nontrivial A]
def mix (R : Matrix C C ℝ) (q : C → A) (c : C) : A :=
  ∑ d, R d c • q d

omit [DecidableEq C] [Nontrivial A] in
theorem mix_mul (R : Matrix C C ℝ) (q : C → A) (c e : C) :
    mix R q c * mix R q e = ∑ d, ∑ b, (R d c * R b e) • (q d * q b) := by
  unfold mix
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

omit [Nontrivial A] in
theorem mix_car (R : Matrix C C ℝ) (q : C → A) (lam : ℝ)
    (hcar : ∀ d b, q d * q b + q b * q d = if d = b then lam • (1 : A) else 0)
    (c e : C) :
    mix R q c * mix R q e + mix R q e * mix R q c =
      (lam * ∑ d, R d c * R d e) • (1 : A) := by
  rw [mix_mul, mix_mul, Finset.sum_comm (f := fun d b => (R d e * R b c) • (q d * q b))]
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  calc
    _ = ∑ d, ∑ b, (R d c * R b e) • (q d * q b + q b * q d) := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_comm (R b e) (R d c), smul_add]
    _ = ∑ d, ((R d c * R d e) * lam) • (1 : A) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_eq_single d]
      · rw [hcar, ite_eq_left rfl, smul_smul]
      · intro b _ hb
        rw [hcar, ite_eq_right hb.symm, smul_zero]
      · simp
    _ = _ := by
      rw [← Finset.sum_smul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring

theorem gauge_orthogonal_of_car (R : Matrix C C ℝ) (q : C → A) (U : A)
    (lam : ℝ) (hlam : lam ≠ 0) (hU : IsUnit U)
    (hcar : ∀ d b, q d * q b + q b * q d = if d = b then lam • (1 : A) else 0)
    (hq : ∀ c, U * q c = mix R q c * U) :
    R * R.transpose = 1 := by
  have hcols : R.transpose * R = 1 := by
    ext c e
    have ht (d b : C) : U * (q d * q b) = (mix R q d * mix R q b) * U := by
      rw [← mul_assoc, hq, mul_assoc, hq, ← mul_assoc]
    have h : ((if c = e then lam • (1 : A) else 0) : A) =
        (lam * ∑ d, R d c * R d e) • (1 : A) := by
      apply hU.mul_left_inj.mp
      calc
        _ = U * (q c * q e + q e * q c) := by
          rw [hcar]
          split_ifs <;> simp
        _ = _ := by rw [mul_add, ht, ht, ← add_mul, mix_car R q lam hcar]
    have hs : (if c = e then lam else 0) = lam * ∑ d, R d c * R d e := by
      apply smul_left_injective ℝ (one_ne_zero : (1 : A) ≠ 0)
      simpa only [ite_smul, zero_smul] using h
    change (∑ d, R d c * R d e) = (1 : Matrix C C ℝ) c e
    rw [Matrix.one_apply]
    split_ifs at hs ⊢
    · exact (mul_left_cancel₀ hlam (by simpa using hs)).symm
    · exact (mul_left_cancel₀ hlam (by simpa using hs)).symm
  exact mul_eq_one_comm.mp hcols

#print axioms mix_mul
#print axioms mix_car
#print axioms gauge_orthogonal_of_car
end
end FCP.BMNGauge
