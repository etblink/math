import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! SUPPLEMENT, Mathlib only. A quarter turn turns one plane into another; quadratics in Clifford generators form a Lie algebra **without a constant term**. -/
set_option autoImplicit false

namespace FCP.QuarterTurn
open NormedSpace

section Turn
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- `[X,Y] = Z` and `[X,Z] = -Y` integrate to a rotation of the pair `(Y, Z)`. -/
theorem turn {X Y Z : A} (h1 : X * Y - Y * X = Z) (h2 : X * Z - Z * X = -Y) (t : ℝ) :
    exp (t • X) * Y = (Real.cos t • Y + Real.sin t • Z) * exp (t • X) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hinv : ∀ s : ℝ, exp (s • X) * exp (-(s • X)) = 1 := fun s => by
    rw [← exp_add_of_commute (Commute.refl (s • X)).neg_right, add_neg_cancel, exp_zero]
  have hinv' : ∀ s : ℝ, exp (-(s • X)) * exp (s • X) = 1 := fun s => by
    rw [← exp_add_of_commute (Commute.refl (s • X)).neg_left, neg_add_cancel, exp_zero]
  let W : ℝ → A := fun s => exp (s • -X) * (Real.cos s • Y + Real.sin s • Z) * exp (s • X)
  have hd : ∀ s, HasDerivAt W 0 s := fun s => by
    have a1 := hasDerivAt_exp_smul_const (-X) s
    have a2 : HasDerivAt (fun s : ℝ => Real.cos s • Y + Real.sin s • Z) (-Real.sin s • Y + Real.cos s • Z) s :=
      ((Real.hasDerivAt_cos s).smul_const Y).add ((Real.hasDerivAt_sin s).smul_const Z)
    have a3 := hasDerivAt_exp_smul_const' X s
    have h := (a1.mul a2).mul a3
    refine h.congr_deriv ?_
    have e : X * (Real.cos s • Y + Real.sin s • Z) - (Real.cos s • Y + Real.sin s • Z) * X = Real.cos s • Z - Real.sin s • Y := by
      calc _ = Real.cos s • (X * Y - Y * X) + Real.sin s • (X * Z - Z * X) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
        _ = _ := by rw [h1, h2, smul_neg, sub_eq_add_neg]
    have e2 : (Real.cos s • Y + Real.sin s • Z) * X = X * (Real.cos s • Y + Real.sin s • Z) - (Real.cos s • Z - Real.sin s • Y) := by rw [← e]; abel
    have g : ∀ a V V' b : A, V * X = X * V - V' → (a * -X * V + a * V') * b + a * V * (X * b) = 0 := fun a V V' b hV => by
      calc _ = a * (-(X * V) + V' + V * X) * b := by noncomm_ring
        _ = 0 := by rw [hV, show -(X * V) + V' + (X * V - V') = 0 by abel, mul_zero, zero_mul]
    exact g _ _ _ _ (e2.trans (by rw [neg_smul]; abel))
  have hc : W t = W 0 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have h0 : W 0 = Y := by simp [W]
  have hW : exp (-(t • X)) * (Real.cos t • Y + Real.sin t • Z) * exp (t • X) = Y := by
    rw [← smul_neg]; exact hc.trans h0
  calc exp (t • X) * Y = exp (t • X) * (exp (-(t • X)) * (Real.cos t • Y + Real.sin t • Z) * exp (t • X)) := by rw [hW]
    _ = (exp (t • X) * exp (-(t • X))) * (Real.cos t • Y + Real.sin t • Z) * exp (t • X) := by noncomm_ring
    _ = _ := by rw [hinv, one_mul]

/-- **Quarter turn.** `exp(½πX)` carries the one-parameter group of `Y` to that of `Z`. -/
theorem quarter {X Y Z : A} (h1 : X * Y - Y * X = Z) (h2 : X * Z - Z * X = -Y) (s : ℝ) :
    exp ((Real.pi / 2) • X) * exp (s • Y) = exp (s • Z) * exp ((Real.pi / 2) • X) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have h := turn h1 h2 (Real.pi / 2)
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at h
  have hs : SemiconjBy (exp ((Real.pi / 2) • X)) (s • Y) (s • Z) := by
    change _ * (s • Y) = (s • Z) * _
    rw [mul_smul_comm, h, smul_mul_assoc]
  exact hs.exp_right
end Turn

section Quadratic
variable {R ι : Type*} [Ring R] [Algebra ℂ R] [Fintype ι]

/-- The quadratic of a matrix. -/
noncomputable def quad (g : ι → R) (A : Matrix ι ι ℂ) : R := ∑ p, ∑ q, (A p q / 4) • (g p * g q)

/-- If `K` rotates the generators by `A` and `A` is skew, then `[K, quad B] = quad [A, B]`: **no constant appears**. -/
theorem commutator_quad (g : ι → R) (K : R) (A B : Matrix ι ι ℂ) (hA : ∀ p q, A p q = -A q p) (hK : ∀ q, K * g q - g q * K = ∑ p, A p q • g p) :
    K * quad g B - quad g B * K = quad g (A * B - B * A) := by
  have h1 : ∀ p q, K * (g p * g q) - g p * g q * K = ∑ r, A r p • (g r * g q) + ∑ r, A r q • (g p * g r) := fun p q => by
    calc _ = (K * g p - g p * K) * g q + g p * (K * g q - g q * K) := by noncomm_ring
      _ = _ := by rw [hK, hK, Finset.sum_mul, Finset.mul_sum]; simp only [smul_mul_assoc, mul_smul_comm]
  have h2 : K * quad g B - quad g B * K = ∑ p, ∑ q, (B p q / 4) • (∑ r, A r p • (g r * g q) + ∑ r, A r q • (g p * g r)) := by
    unfold quad
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h1]
  rw [h2]
  unfold quad
  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Matrix.sub_apply, Matrix.mul_apply, sub_div, sub_smul, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_smul]
  rw [sub_eq_add_neg]
  congr 1
  · rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [show (∑ q, ∑ p, ∑ r, (B p q / 4 * A r p) • (g r * g q)) = ∑ q, ∑ r, ∑ p, (B p q / 4 * A r p) • (g r * g q) from Finset.sum_congr rfl fun q _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    congr 1; ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← neg_smul, hA r q]; congr 1; ring

/-! The same with real coefficients, for a ring whose real and complex scalars agree. -/
variable [SMul ℝ R]

/-- The quadratic of a real matrix, in the form used by the project. -/
noncomputable def quadR (g : ι → R) (A : Matrix ι ι ℝ) : R := ∑ p, ∑ q, (A p q / 4 : ℝ) • (g p * g q)

theorem quadR_eq (hs : ∀ (a : ℝ) (x : R), a • x = (a : ℂ) • x) (g : ι → R) (A : Matrix ι ι ℝ) : quadR g A = quad g (A.map Complex.ofReal) := by
  unfold quadR quad
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [hs, Matrix.map_apply]; push_cast; rfl

theorem commutator_quadR (hs : ∀ (a : ℝ) (x : R), a • x = (a : ℂ) • x) (g : ι → R) (K : R) (A B : Matrix ι ι ℝ) (hA : ∀ p q, A p q = -A q p) (hK : ∀ q, K * g q - g q * K = ∑ p, (A p q : ℝ) • g p) :
    K * quadR g B - quadR g B * K = quadR g (A * B - B * A) := by
  rw [quadR_eq hs, quadR_eq hs, commutator_quad g K (A.map Complex.ofReal) (B.map Complex.ofReal)
    (fun p q => by rw [Matrix.map_apply, Matrix.map_apply, hA p q]; push_cast; rfl)
    (fun q => by rw [hK q]; exact Finset.sum_congr rfl fun p _ => hs _ _)]
  congr 1
  ext p q
  simp [Matrix.mul_apply]

theorem quadR_neg (hs : ∀ (a : ℝ) (x : R), a • x = (a : ℂ) • x) (g : ι → R) (A : Matrix ι ι ℝ) : quadR g (-A) = -quadR g A := by
  rw [quadR_eq hs, quadR_eq hs]; unfold quad
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← neg_smul]; congr 1; simp [neg_div]

/-- The same for operations given separately, so that a concrete operator space can supply its own instances. -/
noncomputable def quadN (mul' : Mul R) (acm : AddCommMonoid R) (g : ι → R) (A : Matrix ι ι ℝ) : R :=
  @Finset.sum ι R acm Finset.univ fun p => @Finset.sum ι R acm Finset.univ fun q => (A p q / 4 : ℝ) • (@HMul.hMul R R R (@instHMul R mul') (g p) (g q))

theorem commutator_native (mul' : Mul R) (sub' : Sub R) (acm : AddCommMonoid R) (hm : mul' = NonUnitalNonAssocSemiring.toMul) (hsb : sub' = SubNegMonoid.toSub) (ha : acm = NonUnitalNonAssocSemiring.toAddCommMonoid)
    (hs : ∀ (a : ℝ) (x : R), a • x = (a : ℂ) • x) (g : ι → R) (K : R) (A B : Matrix ι ι ℝ) (hA : ∀ p q, A p q = -A q p)
    (hK : ∀ q, @HSub.hSub R R R (@instHSub R sub') (@HMul.hMul R R R (@instHMul R mul') K (g q)) (@HMul.hMul R R R (@instHMul R mul') (g q) K) = @Finset.sum ι R acm Finset.univ fun p => (A p q : ℝ) • g p) :
    @HSub.hSub R R R (@instHSub R sub') (@HMul.hMul R R R (@instHMul R mul') K (quadN mul' acm g B)) (@HMul.hMul R R R (@instHMul R mul') (quadN mul' acm g B) K) = quadN mul' acm g (A * B - B * A) := by
  subst hm hsb ha
  exact commutator_quadR hs g K A B hA hK

theorem neg_native (mul' : Mul R) (neg' : Neg R) (acm : AddCommMonoid R) (hm : mul' = NonUnitalNonAssocSemiring.toMul) (hn : neg' = SubNegMonoid.toNeg) (ha : acm = NonUnitalNonAssocSemiring.toAddCommMonoid)
    (hs : ∀ (a : ℝ) (x : R), a • x = (a : ℂ) • x) (g : ι → R) (A : Matrix ι ι ℝ) : quadN mul' acm g (-A) = @Neg.neg R neg' (quadN mul' acm g A) := by
  subst hm hn ha
  exact quadR_neg hs g A
end Quadratic

section Spatial
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- `E_ij - E_ji`. -/
def G (i j : n) : Matrix n n ℝ := Matrix.single i j 1 - Matrix.single j i 1

theorem G_bracket {i j k : n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : G j k * G i k - G i k * G j k = G i j ∧ G j k * G i j - G i j * G j k = -G i k := by
  constructor <;> ·
    unfold G
    simp only [sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.single_mul_single_of_ne _ _ _ _ hik, Matrix.single_mul_single_of_ne _ _ _ _ hik.symm, Matrix.single_mul_single_of_ne _ _ _ _ hjk, Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm, mul_one]
    abel

omit [Fintype n] [DecidableEq n] in
/-- The same relations for `½ γ_i γ_j`. -/
theorem S_bracket {R : Type*} [Ring R] [Algebra ℝ R] (γ : n → R) (hsq : ∀ i, γ i * γ i = 1) (hanti : ∀ i j, i ≠ j → γ i * γ j = -(γ j * γ i)) {i j k : n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((1 / 2 : ℝ) • (γ j * γ k)) * ((1 / 2 : ℝ) • (γ i * γ k)) - ((1 / 2 : ℝ) • (γ i * γ k)) * ((1 / 2 : ℝ) • (γ j * γ k)) = (1 / 2 : ℝ) • (γ i * γ j) ∧
    ((1 / 2 : ℝ) • (γ j * γ k)) * ((1 / 2 : ℝ) • (γ i * γ j)) - ((1 / 2 : ℝ) • (γ i * γ j)) * ((1 / 2 : ℝ) • (γ j * γ k)) = -((1 / 2 : ℝ) • (γ i * γ k)) := by
  have a1 : γ j * γ k * (γ i * γ k) = γ i * γ j := by
    calc _ = γ j * (γ k * γ i) * γ k := by noncomm_ring
      _ = -(γ j * γ i * (γ k * γ k)) := by rw [hanti k i hik.symm]; noncomm_ring
      _ = _ := by rw [hsq, mul_one, hanti j i hij.symm, neg_neg]
  have a2 : γ i * γ k * (γ j * γ k) = -(γ i * γ j) := by
    calc _ = γ i * (γ k * γ j) * γ k := by noncomm_ring
      _ = -(γ i * γ j * (γ k * γ k)) := by rw [hanti k j hjk.symm]; noncomm_ring
      _ = _ := by rw [hsq, mul_one]
  have a3 : γ j * γ k * (γ i * γ j) = -(γ i * γ k) := by
    calc _ = γ j * γ k * -(γ j * γ i) := by rw [hanti i j hij]
      _ = -(γ j * (γ k * γ j) * γ i) := by noncomm_ring
      _ = γ j * γ j * γ k * γ i := by rw [hanti k j hjk.symm]; noncomm_ring
      _ = _ := by rw [hsq, one_mul, hanti k i hik.symm]
  have a4 : γ i * γ j * (γ j * γ k) = γ i * γ k := by
    calc _ = γ i * (γ j * γ j) * γ k := by noncomm_ring
      _ = _ := by rw [hsq, mul_one]
  constructor
  · simp only [smul_mul_smul_comm, a1, a2]; module
  · simp only [smul_mul_smul_comm, a3, a4]; module

/-- Planes without a common axis commute. -/
theorem G_disjoint {i j k l : n} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) : G i j * G k l - G k l * G i j = 0 := by
  unfold G
  simp only [sub_mul, mul_sub, Matrix.single_mul_single_of_ne _ _ _ _ hik, Matrix.single_mul_single_of_ne _ _ _ _ hik.symm, Matrix.single_mul_single_of_ne _ _ _ _ hil, Matrix.single_mul_single_of_ne _ _ _ _ hil.symm, Matrix.single_mul_single_of_ne _ _ _ _ hjk, Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm, Matrix.single_mul_single_of_ne _ _ _ _ hjl, Matrix.single_mul_single_of_ne _ _ _ _ hjl.symm, sub_self]

omit [Fintype n] [DecidableEq n] in
theorem S_disjoint {R : Type*} [Ring R] [Algebra ℝ R] (γ : n → R) (hanti : ∀ i j, i ≠ j → γ i * γ j = -(γ j * γ i)) {i j k l : n} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ((1 / 2 : ℝ) • (γ i * γ j)) * ((1 / 2 : ℝ) • (γ k * γ l)) - ((1 / 2 : ℝ) • (γ k * γ l)) * ((1 / 2 : ℝ) • (γ i * γ j)) = 0 := by
  have h : γ i * γ j * (γ k * γ l) = γ k * γ l * (γ i * γ j) := by
    calc _ = γ i * (γ j * γ k) * γ l := by noncomm_ring
      _ = -((γ i * γ k) * (γ j * γ l)) := by rw [hanti j k hjk]; noncomm_ring
      _ = -(γ k * (γ i * γ l) * γ j) := by rw [hanti i k hik, hanti j l hjl]; noncomm_ring
      _ = _ := by rw [hanti i l hil]; noncomm_ring
  simp only [smul_mul_smul_comm, h, sub_self]

/-- `X² = -1` gives `exp (tX) = cos t + sin t X`. -/
theorem exp_square {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {X : A} (h : X * X = -1) (t : ℝ) : exp (t • X) = Real.cos t • (1 : A) + Real.sin t • X := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let W : ℝ → A := fun s => exp (s • -X) * (Real.cos s • (1 : A) + Real.sin s • X)
  have hd : ∀ s, HasDerivAt W 0 s := fun s => by
    have a1 := hasDerivAt_exp_smul_const (-X) s
    have a2 : HasDerivAt (fun s : ℝ => Real.cos s • (1 : A) + Real.sin s • X) (-Real.sin s • (1 : A) + Real.cos s • X) s :=
      ((Real.hasDerivAt_cos s).smul_const 1).add ((Real.hasDerivAt_sin s).smul_const X)
    refine (a1.mul a2).congr_deriv ?_
    have e : X * (Real.cos s • (1 : A) + Real.sin s • X) = -Real.sin s • (1 : A) + Real.cos s • X := by
      simp only [mul_add, mul_smul_comm, mul_one, h, smul_neg, neg_smul]; abel
    have g : ∀ a V V' : A, X * V = V' → a * -X * V + a * V' = 0 := fun a V V' h => by rw [mul_assoc, neg_mul, h, mul_neg, neg_add_cancel]
    exact g _ _ _ e
  have hc : W t = W 0 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have h0 : W 0 = 1 := by simp [W]
  have hinv : exp (t • X) * exp (t • -X) = 1 := by
    rw [smul_neg, ← exp_add_of_commute (Commute.refl (t • X)).neg_right, add_neg_cancel, exp_zero]
  calc _ = exp (t • X) * W t := by rw [hc, h0, mul_one]
    _ = _ := by simp only [W]; rw [← mul_assoc, hinv, one_mul]
end Spatial

#print axioms quarter
#print axioms commutator_quad
#print axioms commutator_quadR
#print axioms G_bracket
#print axioms S_bracket
#print axioms G_disjoint
#print axioms S_disjoint
#print axioms exp_square
end FCP.QuarterTurn
