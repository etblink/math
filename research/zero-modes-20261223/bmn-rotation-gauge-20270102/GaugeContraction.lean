import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic
namespace FCP.BMNGauge
noncomputable section
open scoped BigOperators
variable {C I A : Type*} [Fintype C] [DecidableEq C] [Fintype I]
  [Ring A] [Algebra ℝ A]

def colorColumn (R : Matrix C C ℝ) (q : I → C → A) (a : I) (c : C) : A :=
  ∑ d, R d c • q a d

def colorPair (q : I → C → A) (a b : I) : A :=
  ∑ c, q a c * q b c

omit [Fintype I] in
theorem color_pair_contraction (R : Matrix C C ℝ) (q : I → C → A)
    (hR : R * R.transpose = 1) (a b : I) :
    (∑ c, colorColumn R q a c * colorColumn R q b c) = colorPair q a b := by
  have hrows (d e : C) : (∑ c, R d c * R e c) = if d = e then 1 else 0 := by
    have h := congrArg (fun L : Matrix C C ℝ => L d e) hR
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  unfold colorColumn colorPair
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hrows, ite_smul, one_smul, zero_smul]
  simp

omit [Fintype I] in
theorem color_pair_intertwine (R : Matrix C C ℝ) (q : I → C → A) (U : A)
    (hR : R * R.transpose = 1)
    (hq : ∀ a c, U * q a c = colorColumn R q a c * U) (a b : I) :
    Commute U (colorPair q a b) := by
  show U * colorPair q a b = colorPair q a b * U
  unfold colorPair
  rw [Finset.mul_sum]
  calc
    _ = ∑ c, (colorColumn R q a c * colorColumn R q b c) * U := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← mul_assoc, hq, mul_assoc, hq, ← mul_assoc]
    _ = _ := by
      rw [← Finset.sum_mul, color_pair_contraction R q hR]
      rfl

def spinBivector (K : Matrix I I ℝ) (q : I → C → A) : A :=
  ∑ a, ∑ b, (K a b / 4) • colorPair q a b

theorem spin_bivector_gauge (R : Matrix C C ℝ) (K : Matrix I I ℝ)
    (q : I → C → A) (U : A)
    (hR : R * R.transpose = 1)
    (hq : ∀ a c, U * q a c = colorColumn R q a c * U) :
    Commute U (spinBivector K q) := by
  show U * spinBivector K q = spinBivector K q * U
  unfold spinBivector
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [(color_pair_intertwine R q U hR hq a b).eq]

section Exp
variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [NormedAlgebra ℝ D]

theorem spin_exponential_gauge (R : Matrix C C ℝ) (K : Matrix I I ℝ) (q : I → C → D)
    (U : D) (hR : R * R.transpose = 1)
    (hq : ∀ a c, U * q a c = colorColumn R q a c * U) (t : ℝ) :
    Commute U (NormedSpace.exp ((t : ℂ) • spinBivector K q)) := by
  exact ((spin_bivector_gauge R K q U hR hq).smul_right (t : ℂ)).exp_right
end Exp

#print axioms color_pair_contraction
#print axioms color_pair_intertwine
#print axioms spin_bivector_gauge
#print axioms spin_exponential_gauge
end
end FCP.BMNGauge
