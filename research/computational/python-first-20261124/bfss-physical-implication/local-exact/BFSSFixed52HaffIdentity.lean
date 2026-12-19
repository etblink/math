import BFSSFixed52GramRecursion

/-! FIXED52 W2 step 6 (owner option B): the matrix Stein–Haff identity for every moment
functional of `block K⁻¹`, in the power-sum basis.

`Gm` is the Gram matrix with polynomial entries, `polar c b = ∑ r, x_(r,c) ∂/∂x_(r,b)` the
polarization derivation, `psum m = tr (Gm ^ m)` the power sums and `Tm` the matrices
`T₀ = 0`, `T_(k+1) = T_k Gm + Gm^(k+1) + psum (k+1) • 1`. The results:

* `polar_psum`: `polar c b (psum (m+1)) = 2 (m+1) (Gm^(m+1)) c b`;
* `sum_polar_pow`: `∑ c, polar c b ((Gm^k) c e) = Tm k b e`;
* `haff`: for every moment functional `F` of `block K⁻¹` and every polynomial `P`,
  `F ((Gm^(k+1)) a e * P) = 1/2 ∑ b, K⁻¹ a b * (9 F ((Gm^k) b e * P) + F (Tm k b e * P)
      + ∑ c, F ((Gm^k) c e * polar c b P))`.

With `P` a product of power sums, `polar_psum` and the Leibniz rule turn the last term into
moments of `Gm^(k+m)`: this is the invariant recursion checked against the determinant MGF in
`explore_haff_invariant_recursion.py`. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace FCP.BFSSFixed52HaffIdentity

open MvPolynomial
open scoped Matrix
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52CovarianceMoments FCP.BFSSFixed52MomentUniqueness
open FCP.BFSSFixed52GramRecursion

/-- Polarization derivation `∑ r, x_(r,c) ∂/∂x_(r,b)`. -/
def polar (c b : Color) : Derivation ℝ Poly Poly :=
  ∑ r : Fin 9, (X (r, c) : Poly) • (pderiv (r, b) : Derivation ℝ Poly Poly)

theorem polar_apply (c b : Color) (P : Poly) :
    polar c b P = ∑ r : Fin 9, X (r, c) * pderiv (r, b) P := by
  simp [polar]

theorem polar_mul (c b : Color) (P Q : Poly) :
    polar c b (P * Q) = polar c b P * Q + P * polar c b Q := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem polar_gram (c b p q : Color) :
    polar c b (gram p q) =
      (if p = b then gram c q else 0) + (if q = b then gram c p else 0) := by
  rw [polar_apply]
  simp_rw [pderiv_gram]
  exact shift_entry b c (p, q)

/-- The Gram matrix with polynomial entries. -/
def Gm : Matrix Color Color Poly := Matrix.of gram

theorem gram_comm (p q : Color) : gram p q = gram q p := by
  unfold gram
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

theorem Gm_pow_symm (k : ℕ) (p q : Color) : (Gm ^ k) p q = (Gm ^ k) q p := by
  have h : Gmᵀ = Gm := by
    ext p q
    simp [Gm, gram_comm]
  rw [← Matrix.transpose_apply (Gm ^ k) q p, Matrix.transpose_pow, h]

/-- Power sums `tr (Gm ^ m)`. -/
def psum (m : ℕ) : Poly := (Gm ^ m).trace

/-- Entrywise polarization of a polynomial matrix. -/
def dM (c b : Color) (M : Matrix Color Color Poly) : Matrix Color Color Poly :=
  M.map (polar c b)

theorem dM_mul (c b : Color) (M N : Matrix Color Color Poly) :
    dM c b (M * N) = dM c b M * N + M * dM c b N := by
  ext i j
  simp only [dM, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, polar_mul,
    Finset.sum_add_distrib]

theorem trace_dM (c b : Color) (M : Matrix Color Color Poly) :
    polar c b M.trace = (dM c b M).trace := by
  simp only [Matrix.trace, Matrix.diag, dM, Matrix.map_apply, map_sum]

theorem trace_dM_pow (c b : Color) (m n : ℕ) :
    (dM c b (Gm ^ (m + 1)) * Gm ^ n).trace =
      ((m : Poly) + 1) * (dM c b Gm * Gm ^ (m + n)).trace := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have e1 : (Gm ^ (m + 1) * (dM c b Gm * Gm ^ n)).trace =
        (dM c b Gm * Gm ^ (m + 1 + n)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_add,
        show n + (m + 1) = m + 1 + n by omega]
    rw [pow_succ Gm (m + 1), dM_mul, add_mul, Matrix.trace_add, Matrix.mul_assoc,
      ← pow_succ' Gm n, ih (n + 1), Matrix.mul_assoc, e1,
      show m + (n + 1) = m + 1 + n by omega]
    push_cast
    ring

theorem trace_dGm_pow (c b : Color) (m : ℕ) :
    (dM c b Gm * Gm ^ m).trace = 2 * (Gm ^ (m + 1)) c b := by
  classical
  have hd (i j : Color) : dM c b Gm i j =
      (if i = b then gram c j else 0) + (if j = b then gram c i else 0) :=
    polar_gram c b i j
  have hsucc : (Gm ^ (m + 1)) c b = ∑ j, gram c j * (Gm ^ m) j b := by
    rw [pow_succ', Matrix.mul_apply]
    rfl
  have ht : (dM c b Gm * Gm ^ m).trace =
      ∑ i, ∑ j, dM c b Gm i j * (Gm ^ m) j i := rfl
  rw [ht]
  simp_rw [hd, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [Fintype.sum_eq_single b (fun i hi => by simp [hi])]
  simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  rw [two_mul]
  congr 1
  · rw [hsucc]
  · rw [hsucc]
    exact Finset.sum_congr rfl fun i _ => by rw [Gm_pow_symm]

theorem polar_psum (c b : Color) (m : ℕ) :
    polar c b (psum (m + 1)) = 2 * ((m : Poly) + 1) * (Gm ^ (m + 1)) c b := by
  rw [psum, trace_dM, ← mul_one (dM c b (Gm ^ (m + 1))), ← pow_zero Gm, trace_dM_pow,
    add_zero, trace_dGm_pow]
  ring

/-- `T₀ = 0`, `T_(k+1) = T_k Gm + Gm^(k+1) + psum (k+1) • 1`. -/
def Tm : ℕ → Matrix Color Color Poly
  | 0 => 0
  | k + 1 => Tm k * Gm + Gm ^ (k + 1) + psum (k + 1) • (1 : Matrix Color Color Poly)

theorem sum_polar_pow (k : ℕ) (b e : Color) :
    ∑ c, polar c b ((Gm ^ k) c e) = Tm k b e := by
  classical
  induction k generalizing e with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Tm, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs
    · exact Derivation.map_one_eq_zero _
    · exact map_zero _
  | succ k ih =>
    have hG (i j : Color) : Gm i j = gram i j := rfl
    have hpow (c : Color) : (Gm ^ (k + 1)) c e = ∑ i, (Gm ^ k) c i * gram i e := by
      rw [pow_succ, Matrix.mul_apply]
      rfl
    simp_rw [hpow, map_sum, polar_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ih, polar_gram, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have h1 : ∑ c, (Gm ^ k) c b * gram c e = (Gm ^ (k + 1)) b e := by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [Gm_pow_symm]; rfl
    have h2 : ∑ c, ∑ i, (if e = b then (Gm ^ k) c i * gram c i else 0) =
        if b = e then psum (k + 1) else 0 := by
      by_cases h : b = e
      · subst h
        simp only [↓reduceIte, psum, Matrix.trace, Matrix.diag]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [hG, gram_comm]
      · simp [Ne.symm h, h]
    rw [h1, h2]
    simp only [Tm, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [add_assoc]
    rfl

theorem regroup (K : Mat) (a : Color) (G : Color → Fin 9 → Color → ℝ) :
    ∑ c, ∑ r : Fin 9, 1 / 2 * ∑ b, K⁻¹ a b * G c r b =
      1 / 2 * ∑ b, K⁻¹ a b * ∑ c, ∑ r : Fin 9, G c r b := by
  calc ∑ c, ∑ r : Fin 9, 1 / 2 * ∑ b, K⁻¹ a b * G c r b
      = ∑ c, ∑ b, ∑ r : Fin 9, 1 / 2 * (K⁻¹ a b * G c r b) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ r : Fin 9, 1 / 2 * (K⁻¹ a b * G c r b) := Finset.sum_comm
    _ = 1 / 2 * ∑ b, K⁻¹ a b * ∑ c, ∑ r : Fin 9, G c r b := by
        simp only [Finset.mul_sum]

/-- The matrix Stein–Haff identity, for every moment functional of `block K⁻¹`. -/
theorem haff {K : Mat} {F : Poly → ℝ} (hF : IsMomentFunctional (block K⁻¹) F)
    (k : ℕ) (P : Poly) (a e : Color) :
    F ((Gm ^ (k + 1)) a e * P) =
      1 / 2 * ∑ b, K⁻¹ a b * (9 * F ((Gm ^ k) b e * P) + F (Tm k b e * P) +
        ∑ c, F ((Gm ^ k) c e * polar c b P)) := by
  classical
  set Q : Color → Poly := fun c => (Gm ^ k) c e * P with hQ
  have h1 : (Gm ^ (k + 1)) a e * P = ∑ c, ∑ r : Fin 9, X (r, a) * (X (r, c) * Q c) := by
    rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Gm, Matrix.of_apply, gram, Finset.sum_mul, hQ, mul_assoc]
  have h2 (b : Color) : ∑ c, ∑ r : Fin 9, F (pderiv (r, b) (X (r, c) * Q c)) =
      9 * F (Q b) + ∑ c, F (polar c b (Q c)) := by
    simp_rw [pderiv_X_mul, hF.add]
    have h3 (c : Color) : F (if c = b then Q c else 0) = if c = b then F (Q b) else 0 := by
      split_ifs with h
      · rw [h]
      · exact moment_zero hF
    simp only [h3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [add_comm]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [polar_apply, moment_sum hF]
  have h4 (b : Color) : ∑ c, F (polar c b (Q c)) =
      F (Tm k b e * P) + ∑ c, F ((Gm ^ k) c e * polar c b P) := by
    simp only [hQ, polar_mul, hF.add, Finset.sum_add_distrib]
    congr 1
    rw [← moment_sum hF, ← Finset.sum_mul, sum_polar_pow]
  rw [h1, moment_sum hF]
  simp_rw [moment_sum hF, step_block hF]
  refine (regroup K a fun c r b => F (pderiv (r, b) (X (r, c) * Q c))).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h2, h4, add_assoc]

#print axioms polar_psum
#print axioms sum_polar_pow
#print axioms haff

end FCP.BFSSFixed52HaffIdentity

end
