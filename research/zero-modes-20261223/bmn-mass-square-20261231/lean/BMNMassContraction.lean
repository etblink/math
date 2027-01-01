import BMNMassAlgebra

/-! The spin contraction in the kinetic-mass anticommutator. The trace
term is explicit: antisymmetrizing a Clifford bilinear without its trace
would in general be false. -/
set_option autoImplicit false
namespace FCP.BMNMassAlgebra
noncomputable section
open scoped BigOperators

variable {R I S C : Type*} [Ring R] [Algebra ℂ R]
  [Fintype I] [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]

def spinBilinear (t : S × C → R) (F : S → S → ℝ) : R :=
  ∑ c, ∑ p, ∑ q, (F p q : ℂ) • (t (p,c) * t (q,c))

omit [DecidableEq S] [DecidableEq C] in
theorem spinBilinear_sub (t : S × C → R) (F H : S → S → ℝ) :
    spinBilinear t (fun p q => F p q - H p q) =
      spinBilinear t F - spinBilinear t H := by
  simp only [spinBilinear, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]

omit [DecidableEq S] [DecidableEq C] in
theorem spinBilinear_smul (t : S × C → R) (F : S → S → ℝ) (a : ℝ) :
    spinBilinear t (fun p q => a * F p q) = (a : ℂ) • spinBilinear t F := by
  simp only [spinBilinear, Complex.ofReal_mul, mul_smul, Finset.smul_sum]

/-- CAR symmetric contraction is exactly the diagonal trace. -/
theorem spinBilinear_transpose (t : S × C → R) (F : S → S → ℝ)
    (hcar : ∀ r s, t r * t s + t s * t r = if r = s then 1 else 0) :
    spinBilinear t F + spinBilinear t (fun p q => F q p) =
      ∑ _c : C, ∑ p : S, (F p p : ℂ) • (1 : R) := by
  unfold spinBilinear
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _c _ => ?_
  rw [Finset.sum_comm (f := fun p q : S => (F q p : ℂ) • (t (p,_c) * t (q,_c))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  simp only [← smul_add, hcar, Prod.mk.injEq, and_true, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- For a trace-zero table, only the skew part contributes.
The coefficient 1/4 matches the doubled skew convention of BMNR1Spin. -/
theorem spinBilinear_double_skew (t : S × C → R) (F : S → S → ℝ)
    (hcar : ∀ r s, t r * t s + t s * t r = if r = s then 1 else 0)
    (htrace : ∑ p, F p p = 0) :
    spinBilinear t F =
      (1/4 : ℂ) • spinBilinear t (fun p q => 2 * (F p q - F q p)) := by
  have hb := spinBilinear_transpose t F hcar
  have hz : (∑ c : C, ∑ p : S, (F p p : ℂ) • (1 : R)) = 0 := by
    simp only [← Finset.sum_smul, ← Complex.ofReal_sum, htrace,
      Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
  rw [hz] at hb
  have ht := eq_neg_of_add_eq_zero_right hb
  rw [spinBilinear_smul, spinBilinear_sub, ht, sub_neg_eq_add, smul_add, ← add_smul, smul_smul]
  norm_num

omit [DecidableEq S] in
theorem differentiated_term (t : S × C → R) (a b : I → S → ℝ) :
    (∑ r : S × C, ∑ s : S × C, t r * t s *
      (if r.2 = s.2 then (-Complex.I * ((∑ i, a i r.1 * b i s.1 : ℝ) : ℂ)) • 1 else 0)) =
      (-Complex.I) • spinBilinear t (fun p q => ∑ i, a i p * b i q) := by
  simp only [Fintype.sum_prod_type, mul_ite, mul_smul_comm, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, spinBilinear]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, ← smul_smul]

end
end FCP.BMNMassAlgebra

#print axioms FCP.BMNMassAlgebra.spinBilinear_sub
#print axioms FCP.BMNMassAlgebra.spinBilinear_smul
#print axioms FCP.BMNMassAlgebra.spinBilinear_transpose
#print axioms FCP.BMNMassAlgebra.spinBilinear_double_skew
#print axioms FCP.BMNMassAlgebra.differentiated_term
