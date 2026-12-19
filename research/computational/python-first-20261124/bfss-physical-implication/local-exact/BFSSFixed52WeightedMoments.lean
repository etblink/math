import BFSSFixed52GaussianVolume
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace FCP.BFSSFixed52WeightedMoments
open MeasureTheory Real MvPolynomial
open scoped Matrix
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume

abbrev Weight := MvPolynomial Index C(Pair, ℝ)

private def atPair (z : Pair) : C(Pair, ℝ) →+* ℝ where
  toFun f := f z
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def value (P : Weight) (z : Pair) (x : Boson) := eval₂ (atPair z) x.ofLp P

theorem value_continuous (P : Weight) : Continuous (Function.uncurry (value P)) := by
  induction P using MvPolynomial.induction_on with
  | C f =>
    simp only [Function.uncurry_def, value, eval₂_C]
    exact f.continuous.comp continuous_fst
  | add p q hp hq =>
    simp only [Function.uncurry_def, value, eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [Function.uncurry_def, value, eval₂_mul, eval₂_X]
    exact hp.mul (show Continuous (fun t : Pair × Boson => t.2 i) by fun_prop)

private theorem shift (a b c : ℝ) (z : Pair) (x : Boson) :
    kernel (a-b/2) (b/2) (c-b/2) z x = exp (b/2 * ‖x‖ ^ 2) * kernel a b c z x := by
  have he : ‖x‖ ^ 2 = ∑ i : Fin 9, ∑ j : Color, x (i,j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp only [Real.norm_eq_abs, sq_abs]
  unfold kernel profile
  rw [he, ← Real.exp_add]
  congr 1
  ring

private theorem absorb {b : ℝ} (hb : 0 < b) (i : Index) (x : Boson) :
    ‖x i‖ ≤ (1 + 2/b) * exp (b/2 * ‖x‖ ^ 2) := by
  have he := Real.add_one_le_exp (b/2 * ‖x‖ ^ 2)
  have h : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  refine (PiLp.norm_apply_le x i).trans (h.trans ?_)
  calc
    _ ≤ (1 + 2/b) * (b/2 * ‖x‖ ^ 2 + 1) := by
      field_simp
      nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg ‖x‖)]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

def weighted (P : Weight) (a b c : ℝ) (z : Pair) (x : Boson) :=
  value P z x * kernel a b c z x

theorem weighted_integrable (P : Weight) {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) :
    Integrable (Function.uncurry (weighted P a b c)) ((law.prod law).prod volume) := by
  induction P using MvPolynomial.induction_on generalizing a b c with
  | C f =>
    simp only [Function.uncurry_def, weighted, value, eval₂_C]
    exact (kernel_integrable hb ha hc).bdd_mul
      (f.continuous.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => f.norm_coe_le_norm t.1)
  | add p q hp hq =>
    simp only [Function.uncurry_def, weighted, value, eval₂_add, add_mul]
    exact (hp hb ha hc).add (hq hb ha hc)
  | mul_X p i hp =>
    have hi := hp (show 0 < b/2 by linarith) (show b/2 ≤ a-b/2 by linarith)
      (show b/2 ≤ c-b/2 by linarith)
    apply (hi.norm.const_mul (1 + 2/b)).mono'
    · exact ((value_continuous (p * X i)).aestronglyMeasurable.mul
        (kernel_integrable hb ha hc).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    rintro ⟨z,x⟩
    simp only [Function.uncurry_def, weighted, value, eval₂_mul, eval₂_X, shift a b c z x, norm_mul,
      Real.norm_of_nonneg (exp_pos _).le]
    have H := mul_le_mul_of_nonneg_left (absorb hb i x)
      (norm_nonneg (eval₂ (atPair z) x.ofLp p))
    exact (mul_le_mul_of_nonneg_right H (norm_nonneg (kernel a b c z x))).trans_eq (by ring)

theorem weighted_swap (P : Weight) {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) :
    (∫ x, ∫ z, weighted P a b c z x ∂law.prod law) =
      ∫ z, (∫ x, weighted P a b c z x) ∂law.prod law :=
  (integral_integral_swap (weighted_integrable P hb ha hc)).symm

def moment : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n+2 => ((n : ℚ)+1)/2 * moment n

private theorem power_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * exp (-(x ^ 2))) volume := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 : ℝ) < (n : ℝ))

private theorem recurrence (n : ℕ) :
    (∫ x : ℝ, x ^ (n+2) * exp (-(x^2))) =
      ((n : ℝ)+1)/2 * (∫ x : ℝ, x ^ n * exp (-(x^2))) := by
  let u := fun x : ℝ => x ^ (n+1)
  let du := fun x : ℝ => ((n : ℝ)+1) * x ^ n
  let v := fun x : ℝ => exp (-(x^2))
  let dv := fun x : ℝ => -2 * x * exp (-(x^2))
  have hu (x : ℝ) : HasDerivAt u (du x) x := by
    simpa [u, du] using (hasDerivAt_pow (n+1) x)
  have hv (x : ℝ) : HasDerivAt v (dv x) x := by
    convert ((hasDerivAt_pow 2 x).neg.exp) using 1
    simp [dv]; ring
  have e (x : ℝ) : u x * dv x = -2 * (x ^ (n+2) * exp (-(x^2))) := by
    unfold u dv; ring
  have d (x : ℝ) : du x * v x = ((n : ℝ)+1) * (x ^ n * exp (-(x^2))) := by
    unfold du v; ring
  have he : Integrable (u * dv) volume := by
    simpa only [← e, Pi.mul_def] using (power_integrable (n+2)).const_mul (-2)
  have hd : Integrable (du * v) volume := by
    simpa only [← d, Pi.mul_def] using (power_integrable n).const_mul ((n : ℝ)+1)
  have H := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hv x)
    he hd (power_integrable (n+1))
  simp_rw [e, d, integral_const_mul] at H
  linarith

theorem scalar_moment : ∀ n : ℕ, (∫ x : ℝ, x ^ n * exp (-(x^2))) = (moment n : ℝ) * √π
  | 0 => by simpa [moment] using integral_gaussian 1
  | 1 => by
    have h := integral_neg_eq_self (fun x : ℝ => x * exp (-(x^2))) volume
    simp only [neg_sq, neg_mul, integral_neg] at h
    simp [moment]
    linarith
  | n+2 => by
    rw [recurrence, scalar_moment n, moment]
    push_cast
    ring

theorem product_moment (d : Index → ℕ) :
    (∫ y : Index → ℝ, (∏ i, y i ^ d i) * exp (-(y ⬝ᵥ y))) =
      ((∏ i, moment (d i) : ℚ) : ℝ) * (√π) ^ 27 := by
  have he (y : Index → ℝ) : exp (-(y ⬝ᵥ y)) = ∏ i, exp (-(y i ^ 2)) := by
    rw [← Real.exp_sum]; simp [dotProduct, sq]
  simp_rw [he, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) => x ^ d i * exp (-(x^2)))]
  simp_rw [scalar_moment, Finset.prod_mul_distrib]
  simp [Index, Color]

private theorem product_integrable (d : Index → ℕ) :
    Integrable (fun y : Index → ℝ => (∏ i, y i ^ d i) * exp (-(y ⬝ᵥ y))) volume := by
  have he (y : Index → ℝ) : exp (-(y ⬝ᵥ y)) = ∏ i, exp (-(y i ^ 2)) := by
    rw [← Real.exp_sum]; simp [dotProduct, sq]
  simp_rw [he, ← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (μ := fun _ : Index => volume)
    (f := fun i (x : ℝ) => x ^ d i * exp (-(x^2))) (fun i => power_integrable (d i))

abbrev Poly := MvPolynomial Index ℝ

def normalMoment (P : Poly) : ℝ :=
  ∑ d ∈ P.support, P.coeff d * ((∏ i, moment (d i) : ℚ) : ℝ)

theorem polynomial_moment (P : Poly) :
    (∫ y : Index → ℝ, eval y P * exp (-(y ⬝ᵥ y))) = normalMoment P * (√π) ^ 27 := by
  have he (y : Index → ℝ) (d : Index →₀ ℕ) :
      (∏ i ∈ d.support, y i ^ d i) = ∏ i, y i ^ d i :=
    Finsupp.prod_fintype d (fun i e => y i ^ e) (fun i => pow_zero _)
  simp_rw [eval_eq, he, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, product_moment, normalMoment, Finset.sum_mul, mul_assoc]
  · intro d _
    exact (product_integrable d).const_mul (P.coeff d)

def pull (T : Matrix Index Index ℝ) (P : Poly) : Poly :=
  eval₂ MvPolynomial.C (fun i => ∑ j, MvPolynomial.C (T i j) * X j) P

theorem eval_pull (T : Matrix Index Index ℝ) (P : Poly) (y : Index → ℝ) :
    eval y (pull T P) = eval (T *ᵥ y) P := by
  induction P using MvPolynomial.induction_on with
  | C f => simp [pull]
  | add p q hp hq =>
    unfold pull at *
    rw [eval₂_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    unfold pull at *
    rw [eval₂_mul, map_mul, hp, eval₂_X, map_mul, eval_X]
    simp [Matrix.mulVec, dotProduct]

theorem matrix_moment {A : Mat} (ha : A.PosDef) :
    ∃ B : Matrix Index Index ℝ, Bᵀ * B = block A ∧ B.det ≠ 0 ∧
      ∀ P : Poly, (∫ x : Boson, eval x.ofLp P * exp (-quad A x.ofLp)) =
        normalMoment (pull B⁻¹ P) * ((√π) ^ 27 / (√A.det) ^ 9) := by
  obtain ⟨B,hB,hn,ht⟩ := insertion_transport ha
  refine ⟨B,hB,hn,fun P => ?_⟩
  have hm : Measurable (fun y : Index → ℝ => eval y P) := by
    simp_rw [eval_eq]
    fun_prop
  rw [ht _ hm, ← mul_div_assoc, ← polynomial_moment]
  simp_rw [eval_pull]

def specialize (P : Weight) (z : Pair) : Poly := MvPolynomial.map (atPair z) P

def pairMatrix (a b c : ℝ) (z : Pair) : Mat :=
  precision ((a+c)/2) ((a-b)/2) ((c-b)/2) z.1 z.2

theorem weighted_reduction {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) :
    ∃ B : Pair → Matrix Index Index ℝ,
      (∀ z, (B z)ᵀ * B z = block (pairMatrix a b c z) ∧ (B z).det ≠ 0) ∧
      ∀ P : Weight, (∫ x, ∫ z, weighted P a b c z x ∂law.prod law) =
        ∫ z, normalMoment (pull (B z)⁻¹ (specialize P z)) *
          ((√π) ^ 27 / (√(pairMatrix a b c z).det) ^ 9) ∂law.prod law := by
  have hp (z : Pair) : (pairMatrix a b c z).PosDef :=
    precision_pos (by linarith) (by linarith) (by linarith) z.1 z.2
  choose B hB hn ht using fun z => matrix_moment (hp z)
  refine ⟨B, fun z => ⟨hB z, hn z⟩, fun P => ?_⟩
  rw [weighted_swap P hb ha hc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  simpa only [weighted, value, kernel, profile_pair, pairMatrix, specialize, eval_map] using
    ht z (specialize P z)

#print axioms weighted_integrable
#print axioms weighted_swap
#print axioms scalar_moment
#print axioms product_moment
#print axioms polynomial_moment
#print axioms eval_pull
#print axioms matrix_moment
#print axioms weighted_reduction
end FCP.BFSSFixed52WeightedMoments
