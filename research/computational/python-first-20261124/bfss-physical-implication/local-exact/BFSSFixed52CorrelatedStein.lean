import BFSSFixed52Stein

/-! FIXED52 W2 step 2 (owner option B): Gaussian integration by parts after the linear
change of variables `pull T`. For `Φ P = normalMoment (pull T P)`,
`Φ (X k * P) = 1/2 * ∑ l, (T * Tᵀ) k l * Φ (pderiv l P)`, so the moment recursion depends
on `T` only through `T * Tᵀ`. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace FCP.BFSSFixed52CorrelatedStein
open MvPolynomial
open scoped Matrix
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments FCP.BFSSFixed52Stein

theorem normalMoment_zero : normalMoment (0 : Poly) = 0 := by
  rw [← C_0, ← monomial_zero', normalMoment_monomial, zero_mul]

theorem normalMoment_C_mul (c : ℝ) (P : Poly) :
    normalMoment (C c * P) = c * normalMoment P := by
  refine MvPolynomial.induction_on' P ?_ ?_
  · intro d a
    rw [C_mul_monomial, normalMoment_monomial, normalMoment_monomial]
    ring
  · intro p q hp hq
    rw [mul_add, normalMoment_add, normalMoment_add, hp, hq]
    ring

theorem normalMoment_sum {ι : Type*} (s : Finset ι) (f : ι → Poly) :
    normalMoment (∑ i ∈ s, f i) = ∑ i ∈ s, normalMoment (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normalMoment_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, normalMoment_add, ih]

theorem pull_X (T : Matrix Index Index ℝ) (k : Index) :
    pull T (X k) = ∑ j, C (T k j) * X j := by
  simp [pull]

theorem pull_mul (T : Matrix Index Index ℝ) (P Q : Poly) :
    pull T (P * Q) = pull T P * pull T Q := by
  simp [pull]

theorem pull_zero (T : Matrix Index Index ℝ) : pull T (0 : Poly) = 0 := by
  simp [pull]

theorem pull_add (T : Matrix Index Index ℝ) (P Q : Poly) :
    pull T (P + Q) = pull T P + pull T Q := by
  simp [pull]

/-- Chain rule for the partial derivative through the linear substitution `pull T`. -/
theorem pderiv_pull (T : Matrix Index Index ℝ) (j : Index) (P : Poly) :
    pderiv j (pull T P) = ∑ l, C (T l j) * pull T (pderiv l P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add p q hp hq =>
    rw [pull_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [map_add, pull_add, mul_add]
  | mul_X p i hp =>
    rw [pull_mul, Derivation.leibniz, hp, pull_X]
    have hX : pderiv j (∑ m, C (T i m) * X m : Poly) = C (T i j) := by
      classical
      simp [pderiv_X, Pi.single_apply]
    rw [hX]
    have hr (l : Index) : pull T (pderiv l (p * X i)) =
        pull T (pderiv l p) * pull T (X i) + (if l = i then pull T p else 0) := by
      classical
      rw [Derivation.leibniz, pderiv_X, pull_add]
      by_cases h : l = i
      · subst h
        simp [pull_mul, pull_X]
        ring
      · simp [pull_mul, pull_X, h, pull_zero]
        ring
    simp_rw [hr, mul_add, Finset.sum_add_distrib, pull_X]
    classical
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_mul]
    have hs : ∑ l, C (T l j) * (pull T (pderiv l p) * ∑ m, C (T i m) * X m) =
        (∑ m, C (T i m) * X m) * ∑ l, C (T l j) * pull T (pderiv l p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hs]
    ring

/-- Correlated Gaussian integration by parts. -/
theorem correlated_stein (T : Matrix Index Index ℝ) (k : Index) (P : Poly) :
    normalMoment (pull T (X k * P)) =
      1 / 2 * ∑ l, (T * Tᵀ) k l * normalMoment (pull T (pderiv l P)) := by
  rw [pull_mul, pull_X, Finset.sum_mul, normalMoment_sum]
  simp_rw [mul_assoc, normalMoment_C_mul, stein, pderiv_pull, normalMoment_sum,
    normalMoment_C_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

#print axioms normalMoment_C_mul
#print axioms normalMoment_sum
#print axioms pderiv_pull
#print axioms correlated_stein

end FCP.BFSSFixed52CorrelatedStein
end
