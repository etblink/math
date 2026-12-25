import ValleyAlgebra

/-! LOCAL CANDIDATE, not qualified. The lowest fermion state in the valley, as a smooth covariant function of the valley direction.

`vec σ q = (1 + σ √2 q·θ_a) exp(X q) vac`, `σ = ±1`. It is smooth in `q ∈ ℝ³`, satisfies the valley condition and `√2 q·θ_a vec = σ vec` for `|q| = 1`, is covariant under rotations of the
colour index implemented on the fermions, and `‖vec 1 q‖² + ‖vec (-1) q‖² ≥ 4 ‖vac‖²`. The vector `vac` is only assumed to be killed by the annihilation operators and to be invariant. -/
set_option autoImplicit false

namespace FCP.ValleyVector
noncomputable section
open Complex FCP.ValleyAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (θ : Fin 16 → Fin 3 → (E →L[ℂ] E)) (vac : E)

def ground (q : Fin 3 → ℝ) : E := NormedSpace.exp (X θ q) vac

/-- The light Majorana operator in the direction `q`, normalised to square 1. -/
def light (a : Fin 16) (q : Fin 3 → ℝ) : E →L[ℂ] E := ((Real.sqrt 2 : ℝ) : ℂ) • dot (θ a) q

def vec (a : Fin 16) (σ : ℝ) (q : Fin 3 → ℝ) : E := ground θ vac q + (σ : ℂ) • light θ a q (ground θ vac q)

variable {θ vac}

theorem sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem light_sq (h : CAR θ) (a : Fin 16) {q : Fin 3 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) (v : E) : light θ a q (light θ a q v) = v := by
  change (light θ a q * light θ a q) v = v
  unfold light
  rw [smul_mul_assoc, mul_smul_comm, dot_sq h a hq, smul_smul, smul_smul, sqrt_two_sq]
  norm_num

/-- **Valley condition.** -/
theorem cond_ground (h : CAR θ) (hv : ∀ b A, minus θ b A vac = 0) (b : Fin 16) {q m : Fin 3 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) (hm : q 0 * m 0 + q 1 * m 1 + q 2 * m 2 = 0) :
    cond θ b q m (ground θ vac q) = 0 := by
  change (cond θ b q m * NormedSpace.exp (X θ q)) vac = 0
  rw [cond_exp h b hq hm]
  change NormedSpace.exp (X θ q) (cond (minus θ) b q m vac) = 0
  have h1 : cond (minus θ) b q m vac = 0 := by
    unfold ValleyAlgebra.cond dot
    change I • ((m 0 : ℂ) • minus θ b 0 vac + (m 1 : ℂ) • minus θ b 1 vac + (m 2 : ℂ) • minus θ b 2 vac) -
      (sg b : ℂ) • ((cr q m 0 : ℂ) • minus θ (cl b) 0 vac + (cr q m 1 : ℂ) • minus θ (cl b) 1 vac + (cr q m 2 : ℂ) • minus θ (cl b) 2 vac) = 0
    simp only [hv, smul_zero, add_zero, sub_zero]
  rw [h1, map_zero]

theorem cond_vec (h : CAR θ) (hv : ∀ b A, minus θ b A vac = 0) (a b : Fin 16) (σ : ℝ) {q m : Fin 3 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) (hm : q 0 * m 0 + q 1 * m 1 + q 2 * m 2 = 0) :
    cond θ b q m (vec θ vac a σ q) = 0 := by
  have h1 := cond_ground h hv b hq hm
  have h2 : cond θ b q m (dot (θ a) q (ground θ vac q)) = 0 := by
    change (cond θ b q m * dot (θ a) q) (ground θ vac q) = 0
    rw [cond_dot h a b hm]
    change -(dot (θ a) q (cond θ b q m (ground θ vac q))) = 0
    rw [h1, map_zero, neg_zero]
  unfold vec light
  change cond θ b q m (ground θ vac q + (σ : ℂ) • ((Real.sqrt 2 : ℝ) : ℂ) • dot (θ a) q (ground θ vac q)) = 0
  rw [map_add, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero]

theorem light_vec (h : CAR θ) (a : Fin 16) {σ : ℝ} (hσ : σ * σ = 1) {q : Fin 3 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) : light θ a q (vec θ vac a σ q) = (σ : ℂ) • vec θ vac a σ q := by
  unfold vec
  rw [map_add, map_smul, light_sq h a hq, smul_add, smul_smul, ← Complex.ofReal_mul, hσ, Complex.ofReal_one, one_smul, add_comm]

/-- The overlap with the vacuum does not depend on `q`. -/
theorem vac_ground (hs : ∀ b A x y, inner ℂ (θ b A x) y = inner ℂ x (θ b A y)) (hv : ∀ b A, minus θ b A vac = 0) (q : Fin 3 → ℝ) : inner ℂ vac (ground θ vac q) = inner ℂ vac vac := by
  have h1 : ∀ b A y, inner ℂ vac (plus θ b A y) = (0 : ℂ) := fun b A y => by
    have h2 : inner ℂ (minus θ b A vac) y = inner ℂ vac (plus θ b A y) := by
      unfold minus plus
      change inner ℂ ((1 / 2 : ℂ) • (θ b A vac + (I * (tsgn b : ℂ)) • θ (par b) A vac)) y = inner ℂ vac ((1 / 2 : ℂ) • (θ b A y - (I * (tsgn b : ℂ)) • θ (par b) A y))
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, hs, hs, map_mul, conj_I, map_intCast,
        show (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 by rw [map_div₀, map_one, map_ofNat]]
      ring
    rw [← h2, hv, inner_zero_left]
  have h2 : ∀ B C y, inner ℂ vac (W θ B C y) = (0 : ℂ) := fun B C y => by
    unfold W
    rw [sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    change inner ℂ vac ((sg b : ℂ) • plus θ b B (plus θ (cl b) C y)) = 0
    rw [inner_smul_right, h1, mul_zero]
  have h3 : ∀ y, inner ℂ vac (X θ q y) = (0 : ℂ) := fun y => by
    unfold X
    change inner ℂ vac ((-(I / 2)) • ((q 0 : ℂ) • (W θ 1 2 y - W θ 2 1 y) + (q 1 : ℂ) • (W θ 2 0 y - W θ 0 2 y) + (q 2 : ℂ) • (W θ 0 1 y - W θ 1 0 y))) = 0
    simp only [inner_smul_right, inner_add_right, inner_sub_right, h2, sub_self, mul_zero, add_zero]
  have e : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X θ q ^ n) (NormedSpace.exp (X θ q)) := NormedSpace.exp_series_hasSum_exp' _
  have h4 := ((innerSL ℂ vac).comp (ContinuousLinearMap.apply ℂ E vac)).hasSum e
  refine h4.unique ?_
  have h5 : ∀ n : ℕ, n ≠ 0 → ((innerSL ℂ vac).comp (ContinuousLinearMap.apply ℂ E vac)) (((n.factorial : ℂ)⁻¹) • X θ q ^ n) = 0 := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    change inner ℂ vac ((((k + 1).factorial : ℂ)⁻¹) • (X θ q ^ (k + 1)) vac) = 0
    rw [inner_smul_right, pow_succ']
    change _ * inner ℂ vac (X θ q ((X θ q ^ k) vac)) = 0
    rw [h3, mul_zero]
  have h6 := hasSum_single (f := fun n : ℕ => ((innerSL ℂ vac).comp (ContinuousLinearMap.apply ℂ E vac)) (((n.factorial : ℂ)⁻¹) • X θ q ^ n)) 0 h5
  convert h6 using 1
  change _ = inner ℂ vac (((Nat.factorial 0 : ℂ)⁻¹) • (X θ q ^ 0) vac)
  rw [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]; rfl

theorem vac_le_ground (hs : ∀ b A x y, inner ℂ (θ b A x) y = inner ℂ x (θ b A y)) (hv : ∀ b A, minus θ b A vac = 0) (q : Fin 3 → ℝ) : ‖vac‖ ≤ ‖ground θ vac q‖ := by
  by_cases h0 : ‖vac‖ = 0
  · rw [h0]; exact norm_nonneg _
  have h1 := norm_inner_le_norm (𝕜 := ℂ) vac (ground θ vac q)
  rw [vac_ground hs hv, inner_self_eq_norm_sq_to_K, norm_pow] at h1
  have h2 : ‖((‖vac‖ : ℝ) : ℂ)‖ = ‖vac‖ := by rw [Complex.norm_real, norm_norm]
  change ‖((‖vac‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at h1
  rw [h2, pow_two] at h1
  exact le_of_mul_le_mul_left h1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- **Lower bound.** One of the two signs gives a vector that is not small. -/
theorem vec_norms (h : CAR θ) (hs : ∀ b A x y, inner ℂ (θ b A x) y = inner ℂ x (θ b A y)) (hv : ∀ b A, minus θ b A vac = 0) (a : Fin 16) {q : Fin 3 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) :
    4 * ‖vac‖ ^ 2 ≤ ‖vec θ vac a 1 q‖ ^ 2 + ‖vec θ vac a (-1) q‖ ^ 2 := by
  have h1 : ‖light θ a q (ground θ vac q)‖ ^ 2 = ‖ground θ vac q‖ ^ 2 := by
    have hl : ∀ x y, inner ℂ (light θ a q x) y = inner ℂ x (light θ a q y) := fun x y => by
      unfold light dot
      change inner ℂ (((Real.sqrt 2 : ℝ) : ℂ) • ((q 0 : ℂ) • θ a 0 x + (q 1 : ℂ) • θ a 1 x + (q 2 : ℂ) • θ a 2 x)) y =
        inner ℂ x (((Real.sqrt 2 : ℝ) : ℂ) • ((q 0 : ℂ) • θ a 0 y + (q 1 : ℂ) • θ a 1 y + (q 2 : ℂ) • θ a 2 y))
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hs, Complex.conj_ofReal]
    have h2 := hl (ground θ vac q) (light θ a q (ground θ vac q))
    rw [light_sq h a hq, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
    exact_mod_cast h2
  have h2 := parallelogram_law_with_norm ℂ (ground θ vac q) (light θ a q (ground θ vac q))
  have e1 : vec θ vac a 1 q = ground θ vac q + light θ a q (ground θ vac q) := by unfold vec; rw [Complex.ofReal_one, one_smul]
  have e2 : vec θ vac a (-1) q = ground θ vac q - light θ a q (ground θ vac q) := by unfold vec; rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_eq_add_neg]
  have h3 := vac_le_ground hs hv q
  have h4 : ‖vac‖ ^ 2 ≤ ‖ground θ vac q‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [e1, e2]
  nlinarith [h1, h2, h4]

/-- **Smoothness.** -/
theorem vec_contDiff (a : Fin 16) (σ : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → Fin 3 → ℝ} {n : WithTop ℕ∞} (hf : ∀ A, ContDiff ℝ n fun x => f x A) :
    ContDiff ℝ n fun x => vec θ vac a σ (f x) := by
  have hc : ∀ A, ContDiff ℝ n fun x : F => ((f x A : ℝ) : ℂ) := fun A => Complex.ofRealCLM.contDiff.comp (hf A)
  have hT : ∀ (T : E →L[ℂ] E) {c : F → ℂ}, ContDiff ℝ n c → ContDiff ℝ n fun x : F => c x • T := fun T c h => h.smul contDiff_const
  have h1 : ContDiff ℝ n fun x : F => X θ (f x) := by
    unfold X
    exact ContDiff.const_smul _ (((hT _ (hc 0)).add (hT _ (hc 1))).add (hT _ (hc 2)))
  have h2 : ContDiff ℝ n (NormedSpace.exp : (E →L[ℂ] E) → (E →L[ℂ] E)) := by
    have h3 : ContDiff ℂ n (NormedSpace.exp : (E →L[ℂ] E) → (E →L[ℂ] E)) := AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic x
    exact h3.restrict_scalars ℝ
  have h4 : ContDiff ℝ n fun x : F => ground θ vac (f x) := by
    unfold ground
    exact ((ContinuousLinearMap.apply ℂ E vac).restrictScalars ℝ).contDiff.comp (h2.comp h1)
  have h5 : ContDiff ℝ n fun x : F => dot (θ a) (f x) := by
    unfold dot
    exact ((hT _ (hc 0)).add (hT _ (hc 1))).add (hT _ (hc 2))
  unfold vec light
  refine h4.add (ContDiff.const_smul _ (ContDiff.const_smul _ ?_))
  have h6 : ContDiff ℂ n fun p : (E →L[ℂ] E) × E => p.1 p.2 := isBoundedBilinearMap_apply.contDiff
  exact (h6.restrict_scalars ℝ).comp (h5.prodMk h4)

/-! ### Covariance -/

/-- Rotated colour vector, in the convention of the gauge action. -/
def turn (R : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ := fun B => ∑ A, R A B * q A

theorem cofactors {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R * R.transpose = 1) (hd : R.det = 1) : R.adjugate = R.transpose := by
  calc R.adjugate = R.adjugate * (R * R.transpose) := by rw [hR, mul_one]
    _ = R.transpose := by rw [← mul_assoc, Matrix.adjugate_mul, hd, one_smul, one_mul]

section Covariance
variable {U : E →L[ℂ] E} {R : Matrix (Fin 3) (Fin 3) ℝ}

theorem plus_cov (hU : ∀ b A, U * θ b A = ∑ B, (R A B : ℂ) • (θ b B * U)) (b : Fin 16) (A : Fin 3) : U * plus θ b A = ∑ B, (R A B : ℂ) • (plus θ b B * U) := by
  unfold plus
  rw [mul_smul_comm, mul_sub, mul_smul_comm, hU, hU]
  simp only [Fin.sum_univ_three, smul_mul_assoc, sub_mul]
  module

theorem W_cov (hU : ∀ b A, U * θ b A = ∑ B, (R A B : ℂ) • (θ b B * U)) (A A' : Fin 3) : U * W θ A A' = ∑ B, ∑ C, ((R A B : ℂ) * (R A' C : ℂ)) • (W θ B C * U) := by
  have h1 : ∀ b, U * (plus θ b A * plus θ (cl b) A') = ∑ B, ∑ C, ((R A B : ℂ) * (R A' C : ℂ)) • ((plus θ b B * plus θ (cl b) C) * U) := fun b => by
    rw [← mul_assoc, plus_cov hU, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [smul_mul_assoc, mul_assoc, plus_cov hU, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [mul_smul_comm, smul_smul, mul_assoc]
  unfold W
  simp only [Finset.mul_sum, mul_smul_comm, h1, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _

theorem X_cov (hU : ∀ b A, U * θ b A = ∑ B, (R A B : ℂ) • (θ b B * U)) (hR : R * R.transpose = 1) (hd : R.det = 1) (q : Fin 3 → ℝ) : U * X θ q = X θ (turn R q) * U := by
  have c := cofactors hR hd
  rw [Matrix.adjugate_fin_three] at c
  have e : ∀ i j, ((R.transpose i j : ℝ) : ℂ) = (R j i : ℂ) := fun _ _ => rfl
  have c' : ∀ i j, (((!![R 1 1 * R 2 2 - R 1 2 * R 2 1, -(R 0 1 * R 2 2) + R 0 2 * R 2 1, R 0 1 * R 1 2 - R 0 2 * R 1 1; -(R 1 0 * R 2 2) + R 1 2 * R 2 0, R 0 0 * R 2 2 - R 0 2 * R 2 0,
      -(R 0 0 * R 1 2) + R 0 2 * R 1 0; R 1 0 * R 2 1 - R 1 1 * R 2 0, -(R 0 0 * R 2 1) + R 0 1 * R 2 0, R 0 0 * R 1 1 - R 0 1 * R 1 0] : Matrix (Fin 3) (Fin 3) ℝ) i j : ℝ) : ℂ) = (R j i : ℂ) :=
    fun i j => by rw [c]; rfl
  have c00 := c' 0 0; have c01 := c' 0 1; have c02 := c' 0 2; have c10 := c' 1 0; have c11 := c' 1 1; have c12 := c' 1 2; have c20 := c' 2 0; have c21 := c' 2 1; have c22 := c' 2 2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one] at c00 c01 c02 c10 c11 c12 c20 c21 c22
  push_cast at c00 c01 c02 c10 c11 c12 c20 c21 c22
  unfold X turn
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, add_mul, sub_mul, W_cov hU, Fin.sum_univ_three]
  push_cast
  match_scalars <;> first | ring1 | linear_combination (-I / 2) * ((q 0 : ℂ) * c00 + (q 1 : ℂ) * c01 + (q 2 : ℂ) * c02) | linear_combination (I / 2) * ((q 0 : ℂ) * c00 + (q 1 : ℂ) * c01 + (q 2 : ℂ) * c02) | linear_combination (-I / 2) * ((q 0 : ℂ) * c10 + (q 1 : ℂ) * c11 + (q 2 : ℂ) * c12) | linear_combination (I / 2) * ((q 0 : ℂ) * c10 + (q 1 : ℂ) * c11 + (q 2 : ℂ) * c12) | linear_combination (-I / 2) * ((q 0 : ℂ) * c20 + (q 1 : ℂ) * c21 + (q 2 : ℂ) * c22) | linear_combination (I / 2) * ((q 0 : ℂ) * c20 + (q 1 : ℂ) * c21 + (q 2 : ℂ) * c22)

theorem exp_semiconj {X Y : E →L[ℂ] E} (h : U * X = Y * U) : U * NormedSpace.exp X = NormedSpace.exp Y * U := by
  have e : ∀ X : E →L[ℂ] E, HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) (NormedSpace.exp X) := fun X => NormedSpace.exp_series_hasSum_exp' X
  have h1 : ∀ n : ℕ, U * X ^ n = Y ^ n * U := fun n => (SemiconjBy.pow_right (show SemiconjBy U X Y from h) n).eq
  refine ((e X).mul_left U).unique (((e Y).mul_right U).congr_fun fun n => ?_)
  rw [mul_smul_comm, smul_mul_assoc, h1]

/-- **Covariance.** -/
theorem vec_cov (hU : ∀ b A, U * θ b A = ∑ B, (R A B : ℂ) • (θ b B * U)) (hR : R * R.transpose = 1) (hd : R.det = 1) (hvac : U vac = vac) (a : Fin 16) (σ : ℝ) (q : Fin 3 → ℝ) :
    U (vec θ vac a σ q) = vec θ vac a σ (turn R q) := by
  have h1 : U (ground θ vac q) = ground θ vac (turn R q) := by
    change (U * NormedSpace.exp (X θ q)) vac = _
    rw [exp_semiconj (X_cov hU hR hd q)]
    change NormedSpace.exp (X θ (turn R q)) (U vac) = _
    rw [hvac]; rfl
  have h2 : U * dot (θ a) q = dot (θ a) (turn R q) * U := by
    unfold dot turn
    simp only [mul_add, mul_smul_comm, hU, Fin.sum_univ_three, add_mul, smul_mul_assoc]
    push_cast
    module
  unfold vec light
  change U (ground θ vac q + (σ : ℂ) • ((Real.sqrt 2 : ℝ) : ℂ) • dot (θ a) q (ground θ vac q)) = _
  rw [map_add, map_smul, map_smul, h1]
  congr 3
  change (U * dot (θ a) q) (ground θ vac q) = _
  rw [h2]
  change dot (θ a) (turn R q) (U (ground θ vac q)) = _
  rw [h1]; rfl
end Covariance

#print axioms cond_vec
#print axioms light_vec
#print axioms vec_norms
#print axioms vec_contDiff
#print axioms vec_cov
end
end FCP.ValleyVector
