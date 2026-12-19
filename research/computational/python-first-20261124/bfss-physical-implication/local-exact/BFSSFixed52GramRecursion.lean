import BFSSFixed52MomentUniqueness

/-! FIXED52 W2 step 5 (owner option B): the moment recursion at the Gram level, for a
general precision matrix, with no diagonalization.

Gram entries `gram p q = ∑ r, X (r,p) * X (r,q)`; a polynomial `f` in the nine ordered
Gram variables is substituted by `gsub f = aeval (fun v => gram v.1 v.2) f`.
For every moment functional `F` for `block K⁻¹` (`IsMomentFunctional`), `gram_recursion`:
`F (gsub (X (a,c) * f)) = 9/2 * K⁻¹ a c * F (gsub f)
   + 1/2 * ∑ b, K⁻¹ a b * F (∑ v, gsub (pderiv v f) * gramShift b c v)`,
`gramShift b c (p,q) = (if p = b then gram c q else 0) + (if q = b then gram c p else 0)`.
This is the recursion checked against the determinant MGF in
`explore_wishart_compression.py` (row covariance `S = K⁻¹/2`). -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace FCP.BFSSFixed52GramRecursion
open MvPolynomial
open scoped Matrix
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52CovarianceMoments FCP.BFSSFixed52MomentUniqueness

abbrev GVar := Color × Color
abbrev GPoly := MvPolynomial GVar ℝ

def gram (p q : Color) : Poly := ∑ r : Fin 9, X (r, p) * X (r, q)

def gsub (f : GPoly) : Poly := aeval (fun v : GVar => gram v.1 v.2) f

def gramShift (b c : Color) (v : GVar) : Poly :=
  (if v.1 = b then gram c v.2 else 0) + (if v.2 = b then gram c v.1 else 0)

theorem moment_zero {S : Matrix Index Index ℝ} {F : Poly → ℝ}
    (hF : IsMomentFunctional S F) : F 0 = 0 := by
  have h := hF.add 0 0
  rw [add_zero] at h
  linarith

theorem moment_sum {S : Matrix Index Index ℝ} {F : Poly → ℝ}
    (hF : IsMomentFunctional S F) {ι : Type*} (s : Finset ι) (g : ι → Poly) :
    F (∑ i ∈ s, g i) = ∑ i ∈ s, F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [moment_zero hF]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hF.add, ih]

/-- Chain rule for a polynomial substitution. -/
theorem pderiv_aeval (g : GVar → Poly) (k : Index) (f : GPoly) :
    pderiv k (aeval g f) = ∑ v, aeval g (pderiv v f) * pderiv k (g v) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [map_add, map_add, add_mul]
  | mul_X p w hp =>
    classical
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    have hr (v : GVar) : aeval g (pderiv v (p * X w)) =
        aeval g (pderiv v p) * g w + (if v = w then aeval g p else 0) := by
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X]
      by_cases h : v = w
      · subst h
        simp
        ring
      · simp [h]
        ring
    simp_rw [hr, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring

theorem pderiv_gram (r : Fin 9) (b p q : Color) :
    pderiv (r, b) (gram p q) =
      (if p = b then X (r, q) else 0) + (if q = b then X (r, p) else 0) := by
  classical
  unfold gram
  rw [map_sum]
  simp only [Derivation.leibniz, pderiv_X, smul_eq_mul]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  · rw [Fintype.sum_eq_single r (fun s hs => by simp [Prod.ext_iff, hs])]
    by_cases h : p = b
    · subst h; simp
    · simp [Prod.ext_iff, h]
  · rw [Fintype.sum_eq_single r (fun s hs => by simp [Prod.ext_iff, hs])]
    by_cases h : q = b
    · subst h; simp
    · simp [Prod.ext_iff, h]


/-- Row-collapsed recursion for any moment functional of `block K⁻¹`. -/
theorem step_block {K : Mat} {F : Poly → ℝ} (hF : IsMomentFunctional (block K⁻¹) F)
    (r : Fin 9) (a : Color) (P : Poly) :
    F (X (r, a) * P) = 1 / 2 * ∑ b : Color, K⁻¹ a b * F (pderiv (r, b) P) := by
  rw [hF.step, Fintype.sum_prod_type]
  congr 1
  simp only [block_apply, ite_mul, zero_mul]
  rw [Fintype.sum_eq_single r (fun s hs => by simp [Ne.symm hs])]
  simp

theorem shift_entry (b c : Color) (v : GVar) :
    ∑ r : Fin 9, X (r, c) * ((if v.1 = b then X (r, v.2) else 0) +
      (if v.2 = b then X (r, v.1) else 0)) = gramShift b c v := by
  unfold gramShift gram
  split_ifs <;> simp [mul_add, Finset.sum_add_distrib]

theorem shift_identity (b c : Color) (f : GPoly) :
    ∑ r : Fin 9, X (r, c) * pderiv (r, b) (gsub f) =
      ∑ v, gsub (pderiv v f) * gramShift b c v := by
  unfold gsub
  simp_rw [pderiv_aeval, pderiv_gram, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← shift_entry b c v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem pderiv_X_mul (r : Fin 9) (b c : Color) (g : Poly) :
    pderiv (r, b) (X (r, c) * g) = X (r, c) * pderiv (r, b) g + (if c = b then g else 0) := by
  classical
  rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
  by_cases h : c = b
  · subst h; simp
  · simp [Prod.ext_iff, h]

/-- General-covariance Gram recursion (row covariance `K⁻¹ / 2`). -/
theorem gram_recursion {K : Mat} {F : Poly → ℝ} (hF : IsMomentFunctional (block K⁻¹) F)
    (a c : Color) (f : GPoly) :
    F (gsub (X (a, c) * f)) =
      9 / 2 * K⁻¹ a c * F (gsub f) +
        1 / 2 * ∑ b, K⁻¹ a b * F (∑ v, gsub (pderiv v f) * gramShift b c v) := by
  have hg : gsub (X (a, c) * f) = ∑ r : Fin 9, X (r, a) * (X (r, c) * gsub f) := by
    unfold gsub
    rw [map_mul, aeval_X]
    simp only [gram, Finset.sum_mul, mul_assoc]
  rw [hg, moment_sum hF]
  simp_rw [step_block hF, pderiv_X_mul, hF.add]
  have h2 (b : Color) : F (if c = b then gsub f else 0) = if c = b then F (gsub f) else 0 := by
    split_ifs
    · rfl
    · exact moment_zero hF
  simp only [h2]
  have h3 : ∑ r : Fin 9, 1 / 2 * ∑ b, K⁻¹ a b *
        (F (X (r, c) * pderiv (r, b) (gsub f)) + if c = b then F (gsub f) else 0) =
      1 / 2 * ∑ b, K⁻¹ a b * ∑ r : Fin 9, F (X (r, c) * pderiv (r, b) (gsub f)) +
        9 / 2 * K⁻¹ a c * F (gsub f) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    push_cast
    ring
  rw [h3, add_comm]
  congr 2
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← moment_sum hF, shift_identity]

#print axioms moment_sum
#print axioms pderiv_aeval
#print axioms pderiv_gram
#print axioms shift_identity
#print axioms gram_recursion

end FCP.BFSSFixed52GramRecursion
end
