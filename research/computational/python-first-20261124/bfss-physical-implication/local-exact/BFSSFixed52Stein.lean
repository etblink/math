import BFSSFixed52WeightedMoments

/-! FIXED52 W2 step 1 (owner option B): Gaussian integration by parts for the exact
normalized moment functional `normalMoment` (weight `exp (-(y ⬝ᵥ y))`, variance 1/2).
`stein` gives `normalMoment (X i * P) = 1/2 * normalMoment (pderiv i P)`, the recursion
that evaluates every polynomial moment exactly from `normalMoment 1 = 1`. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace FCP.BFSSFixed52Stein
open MvPolynomial
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments

/-- Weight of one monomial exponent under the normalized Gaussian. -/
def monoWeight (d : Index →₀ ℕ) : ℝ := ((∏ i, moment (d i) : ℚ) : ℝ)

theorem normalMoment_eq_of_subset (P : Poly) {S : Finset (Index →₀ ℕ)} (h : P.support ⊆ S) :
    normalMoment P = ∑ d ∈ S, P.coeff d * monoWeight d := by
  unfold normalMoment monoWeight
  apply Finset.sum_subset h
  intro d _ hd
  rw [show P.coeff d = 0 from by_contra fun hc => hd (mem_support_iff.mpr hc), zero_mul]

theorem normalMoment_add (P Q : Poly) :
    normalMoment (P + Q) = normalMoment P + normalMoment Q := by
  classical
  rw [normalMoment_eq_of_subset (P + Q) support_add,
    normalMoment_eq_of_subset P (Finset.subset_union_left (s₂ := Q.support)),
    normalMoment_eq_of_subset Q (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by
    rw [show (P + Q).coeff d = P.coeff d + Q.coeff d from rfl, add_mul]

theorem normalMoment_monomial (d : Index →₀ ℕ) (c : ℝ) :
    normalMoment (monomial d c) = c * monoWeight d := by
  classical
  rw [normalMoment_eq_of_subset (monomial d c) (S := {d}) support_monomial_subset,
    Finset.sum_singleton, coeff_monomial]
  simp

theorem normalMoment_one : normalMoment (1 : Poly) = 1 := by
  rw [← C_1, ← monomial_zero', normalMoment_monomial, one_mul, monoWeight]
  simp [moment]

theorem moment_step (m : ℕ) : moment (m + 1) = (m : ℚ) / 2 * moment (m - 1) := by
  cases m with
  | zero => simp [moment]
  | succ n =>
    show moment (n + 2) = ((n + 1 : ℕ) : ℚ) / 2 * moment (n + 1 - 1)
    rw [Nat.add_sub_cancel]
    simp only [moment]
    push_cast
    ring

theorem monoWeight_step (d : Index →₀ ℕ) (i : Index) :
    monoWeight (d + Finsupp.single i 1) = (d i : ℝ) / 2 * monoWeight (d - Finsupp.single i 1) := by
  classical
  have hq : (∏ j, moment ((d + Finsupp.single i 1 : Index →₀ ℕ) j)) =
      (d i : ℚ) / 2 * ∏ j, moment ((d - Finsupp.single i 1 : Index →₀ ℕ) j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => moment ((d - Finsupp.single i 1 : Index →₀ ℕ) j))
        (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, moment ((d + Finsupp.single i 1 : Index →₀ ℕ) j) =
        ∏ j ∈ Finset.univ.erase i, moment ((d - Finsupp.single i 1 : Index →₀ ℕ) j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hij]
    rw [hrest]
    have hplus : (d + Finsupp.single i 1 : Index →₀ ℕ) i = d i + 1 := by simp
    rw [hplus, moment_step]
    have hminus : (d - Finsupp.single i 1 : Index →₀ ℕ) i = d i - 1 := by simp
    rw [hminus]
    ring
  unfold monoWeight
  rw [hq]
  push_cast
  ring

theorem stein_monomial (i : Index) (d : Index →₀ ℕ) (c : ℝ) :
    normalMoment (X i * monomial d c) = 1 / 2 * normalMoment (pderiv i (monomial d c)) := by
  rw [X, monomial_mul_monomial, one_mul, pderiv_monomial, normalMoment_monomial, normalMoment_monomial,
    add_comm (Finsupp.single i 1) d, monoWeight_step]
  ring

/-- Gaussian integration by parts for the normalized moment functional. -/
theorem stein (i : Index) (P : Poly) :
    normalMoment (X i * P) = 1 / 2 * normalMoment (pderiv i P) := by
  refine MvPolynomial.induction_on' P ?_ ?_
  · intro d c
    exact stein_monomial i d c
  · intro p q hp hq
    rw [mul_add, normalMoment_add, map_add, normalMoment_add, hp, hq]
    ring

#print axioms normalMoment_add
#print axioms normalMoment_monomial
#print axioms normalMoment_one
#print axioms moment_step
#print axioms monoWeight_step
#print axioms stein

end FCP.BFSSFixed52Stein
end
