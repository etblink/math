import ValleyDeriv
import ValleyCharge

/-! LOCAL CANDIDATE, not qualified. The charge of a trial function, pointwise.

On the shell `n⁴ ≤ |x_1| ≤ 8 n⁴`, `Σ_{j≠1} |x_j|² ≤ 2 n²`, all error terms are at most `K (1 + g) exp(-g) / n`, `g` the Gaussian exponent. -/
set_option autoImplicit false

namespace FCP.ValleyTrial
noncomputable section
open Complex Filter Topology FCP.ValleyAlgebra FCP.ValleyVector FCP.ValleyCharge FCP.FiveCharges

section Sizes
variable {n : ℝ} {x : P}

theorem shell_one (hn : 2 ≤ n) (h : shell n x) : 1 < pp x := by
  have h1 : (2 : ℝ) ^ 8 ≤ n ^ 8 := pow_le_pow_left₀ (by norm_num) hn 8
  linarith [h.1]

theorem rho_ge (h : shell n x) : n ^ 4 ≤ Real.sqrt (pp x) := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.1)

theorem size_z (hn : 2 ≤ n) (h : shell n x) {i : Fin 9} (hi : i ≠ 1) (A : Fin 3) : |co x i A| ≤ 2 * n := by
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  have h1 : co x i A ^ 2 ≤ zz x := by
    unfold zz
    have h2 : ∀ j B, 0 ≤ (if j = (1 : Fin 9) then 0 else co x j B ^ 2) := fun j B => by split_ifs <;> positivity
    have h3 := Finset.single_le_sum (f := fun j => ∑ B, if j = (1 : Fin 9) then 0 else co x j B ^ 2) (fun j _ => Finset.sum_nonneg fun B _ => h2 j B) (Finset.mem_univ i)
    have h4 := Finset.single_le_sum (f := fun B => if i = (1 : Fin 9) then 0 else co x i B ^ 2) (fun B _ => h2 i B) (Finset.mem_univ A)
    simp only [ite_eq_right hi] at h3 h4
    exact h4.trans h3
  nlinarith [h.2.2, sq_nonneg n]

theorem size_p (A : Fin 3) : |co x 1 A| ≤ Real.sqrt (pp x) := by
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun B => co x 1 B ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ A)

theorem size_c (i : Fin 9) (A : Fin 3) : |cr (co x 1) (co x i) A| ≤ Real.sqrt (cc x) := by
  refine Real.abs_le_sqrt ?_
  have h3 := Finset.single_le_sum (f := fun j => ∑ B, cr (co x 1) (co x j) B ^ 2) (fun j _ => Finset.sum_nonneg fun B _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 := Finset.single_le_sum (f := fun B => cr (co x 1) (co x i) B ^ 2) (fun B _ => sq_nonneg _) (Finset.mem_univ A)
  exact h4.trans h3

/-- `|x_1 × x_j| / |x_1| ≤ (1 + g)/n²`. -/
theorem size_y (hn : 2 ≤ n) (h : shell n x) : Real.sqrt (cc x) ≤ (1 + gg x) / n ^ 2 * Real.sqrt (pp x) := by
  have h1 := shell_one hn h
  have hr := rho_ge h
  have hg := gg_nonneg x
  have hn0 : 0 < n := by linarith
  have hs : 0 < Real.sqrt (pp x) := Real.sqrt_pos.mpr (by linarith)
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h3 : cc x = Real.sqrt 2 * Real.sqrt (pp x) * gg x := by unfold gg; rw [rad_eq h1.le]; field_simp
  have h4 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [h3, mul_pow, div_pow, ← pow_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h5 : Real.sqrt 2 * gg x ≤ (1 + gg x) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right h4 hg, sq_nonneg (gg x)]
  calc Real.sqrt 2 * Real.sqrt (pp x) * gg x * n ^ (2 * 2) = (Real.sqrt 2 * gg x) * (Real.sqrt (pp x) * n ^ 4) := by ring
    _ ≤ (1 + gg x) ^ 2 * (Real.sqrt (pp x) * Real.sqrt (pp x)) := mul_le_mul h5 (mul_le_mul_of_nonneg_left hr hs.le) (by positivity) (by positivity)
    _ = _ := by ring

theorem cross_identity (p a b : Fin 3 → ℝ) (A : Fin 3) : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) * cr a b A =
    -(a 0 * cr p b 0 + a 1 * cr p b 1 + a 2 * cr p b 2) * p A + (a 0 * p 0 + a 1 * p 1 + a 2 * p 2) * cr p b A - (b 0 * p 0 + b 1 * p 1 + b 2 * p 2) * cr p a A := by
  fin_cases A <;> simp [cr] <;> ring

theorem three_le {a b : Fin 3 → ℝ} {S T : ℝ} (hS : 0 ≤ S) (ha : ∀ A, |a A| ≤ S) (hb : ∀ A, |b A| ≤ T) : |a 0 * b 0 + a 1 * b 1 + a 2 * b 2| ≤ 3 * (S * T) := by
  have h : ∀ A, |a A * b A| ≤ S * T := fun A => by rw [abs_mul]; exact mul_le_mul (ha A) (hb A) (abs_nonneg _) hS
  have h1 := abs_add_le (a 0 * b 0 + a 1 * b 1) (a 2 * b 2)
  have h2 := abs_add_le (a 0 * b 0) (a 1 * b 1)
  linarith [h 0, h 1, h 2]

theorem size_cross (hn : 2 ≤ n) (h : shell n x) {i j : Fin 9} (hi : i ≠ 1) (hj : j ≠ 1) (A : Fin 3) : |cr (co x i) (co x j) A| ≤ 18 * (1 + gg x) / n := by
  have h1 := shell_one hn h
  have hn0 : 0 < n := by linarith
  have hs : 0 < Real.sqrt (pp x) := Real.sqrt_pos.mpr (by linarith)
  have hq : Real.sqrt (pp x) * Real.sqrt (pp x) = pp x := Real.mul_self_sqrt (by linarith)
  have hY := size_y hn h
  have hy : 0 ≤ Real.sqrt (cc x) := Real.sqrt_nonneg _
  have e := cross_identity (co x 1) (co x i) (co x j) A
  have e1 : co x 1 0 ^ 2 + co x 1 1 ^ 2 + co x 1 2 ^ 2 = pp x := by unfold pp; rw [Fin.sum_univ_three]
  rw [e1] at e
  have a1 := three_le (by linarith : (0 : ℝ) ≤ 2 * n) (fun A => size_z hn h hi A) (fun A => size_c (x := x) j A)
  have a2 := three_le (by linarith : (0 : ℝ) ≤ 2 * n) (fun A => size_z hn h hi A) (fun A => size_p (x := x) A)
  have a3 := three_le (by linarith : (0 : ℝ) ≤ 2 * n) (fun A => size_z hn h hj A) (fun A => size_p (x := x) A)
  have b1 := mul_le_mul a1 (size_p (x := x) A) (abs_nonneg _) (by positivity)
  have b2 := mul_le_mul a2 (size_c (x := x) j A) (abs_nonneg _) (by positivity)
  have b3 := mul_le_mul a3 (size_c (x := x) i A) (abs_nonneg _) (by positivity)
  have h5 : pp x * |cr (co x i) (co x j) A| ≤ 18 * n * Real.sqrt (cc x) * Real.sqrt (pp x) := by
    rw [← abs_of_pos (by linarith : 0 < pp x), ← abs_mul, e, abs_of_pos (by linarith : 0 < pp x)]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_neg]
    linarith
  have h6 : pp x * |cr (co x i) (co x j) A| ≤ pp x * (18 * (1 + gg x) / n) := by
    refine h5.trans ?_
    calc 18 * n * Real.sqrt (cc x) * Real.sqrt (pp x) ≤ 18 * n * ((1 + gg x) / n ^ 2 * Real.sqrt (pp x)) * Real.sqrt (pp x) := by gcongr
      _ = (Real.sqrt (pp x) * Real.sqrt (pp x)) * (18 * (1 + gg x) / n) := by field_simp
      _ = _ := by rw [hq]
  exact le_of_mul_le_mul_left h6 (by linarith)

theorem size_dgg (hn : 2 ≤ n) (h : shell n x) (A : Fin 3) : |dgg x 1 A| ≤ 217 * (1 + gg x) / n := by
  have h1 := shell_one hn h
  have hn0 : 0 < n := by linarith
  have hg := gg_nonneg x
  have hr := rho_ge h
  have hs : 0 < Real.sqrt (pp x) := Real.sqrt_pos.mpr (by linarith)
  have hq : Real.sqrt (pp x) * Real.sqrt (pp x) = pp x := Real.mul_self_sqrt (by linarith)
  have hY := size_y hn h
  have hy : 0 ≤ Real.sqrt (cc x) := Real.sqrt_nonneg _
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have h3 : |dcc x 1 A| ≤ 216 * n * Real.sqrt (cc x) := by
    have h4 : ∀ j C, |2 * cr (co x 1) (co x j) C * (cr (dir 1 A 1) (co x j) C + cr (co x 1) (dir 1 A j) C)| ≤ 8 * n * Real.sqrt (cc x) := fun j C => by
      by_cases hj : j = 1
      · have h5 : cr (co x 1) (co x j) C = 0 := by rw [hj]; fin_cases C <;> simp [cr] <;> ring
        rw [h5, mul_zero, zero_mul, abs_zero]; positivity
      · have h5 : cr (co x 1) (dir 1 A j) C = 0 := by
          have h6 : dir 1 A j = fun _ => 0 := by funext B; unfold dir; simp [hj]
          rw [h6]; fin_cases C <;> simp [cr]
        have h6 : |cr (dir 1 A 1) (co x j) C| ≤ 4 * n := by
          have h7 : ∀ B, |dir 1 A 1 B| ≤ 1 := fun B => by unfold dir; split_ifs <;> simp
          have h8 : ∀ B B', |dir 1 A 1 B * co x j B'| ≤ 2 * n := fun B B' => by
            rw [abs_mul]; exact (mul_le_mul (h7 B) (size_z hn h hj B') (abs_nonneg _) (by norm_num)).trans (le_of_eq (one_mul _))
          have h9 : ∀ a b : ℝ, |a| ≤ 2 * n → |b| ≤ 2 * n → |a - b| ≤ 4 * n := fun a b ha hb => (abs_sub _ _).trans (by linarith)
          fin_cases C
          · exact h9 _ _ (h8 1 2) (h8 2 1)
          · exact h9 _ _ (h8 2 0) (h8 0 2)
          · exact h9 _ _ (h8 0 1) (h8 1 0)
        rw [h5, add_zero, abs_mul, abs_mul, abs_two]
        have h7 := mul_le_mul (size_c (x := x) j C) h6 (abs_nonneg _) hy
        linarith
    unfold dcc
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => h4 j C)).trans ?_)
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_smul, nsmul_eq_mul]
    norm_num; linarith
  have h5 : |dcc x 1 A / (Real.sqrt 2 * Real.sqrt (pp x))| ≤ 216 * (1 + gg x) / n := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 2 * Real.sqrt (pp x)), div_le_iff₀ (by positivity)]
    calc |dcc x 1 A| ≤ 216 * n * ((1 + gg x) / n ^ 2 * Real.sqrt (pp x)) := h3.trans (by gcongr)
      _ = 216 * (1 + gg x) / n * (1 * Real.sqrt (pp x)) := by field_simp
      _ ≤ _ := by gcongr
  have h6 : |gg x * co x 1 A / pp x| ≤ (1 + gg x) / n := by
    rw [abs_div, abs_mul, abs_of_nonneg hg, abs_of_pos (by linarith : 0 < pp x), div_le_div_iff₀ (by linarith) hn0]
    have h7 : n ≤ Real.sqrt (pp x) := by
      refine le_trans ?_ hr
      have : (1 : ℝ) ≤ n ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    calc gg x * |co x 1 A| * n ≤ (1 + gg x) * Real.sqrt (pp x) * Real.sqrt (pp x) := by
          have := size_p (x := x) A
          gcongr; linarith
      _ = _ := by rw [mul_assoc, hq]
  unfold dgg
  rw [ite_eq_left rfl]
  refine (abs_sub _ _).trans ((add_le_add h5 h6).trans (le_of_eq (by ring)))
end Sizes

/-- What is needed of the function of the valley coordinate. -/
structure Good {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (θ : Fin 16 → Fin 3 → (E →L[ℂ] E)) (a : Fin 16) (σ B : ℝ) (Φ : (Fin 3 → ℝ) → E) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) Φ
  small : ∀ u, sz u ≤ 1 → Φ u = 0
  large : ∀ u, 64 ≤ sz u → Φ u = 0
  bound : ∀ u, ‖Φ u‖ ≤ B
  bound' : ∀ u, ‖fderiv ℝ Φ u‖ ≤ B
  cond : ∀ u, 1 ≤ sz u → ∀ b m, (u 0 / Real.sqrt (sz u)) * m 0 + (u 1 / Real.sqrt (sz u)) * m 1 + (u 2 / Real.sqrt (sz u)) * m 2 = 0 →
    ValleyAlgebra.cond θ b (fun A => u A / Real.sqrt (sz u)) m (Φ u) = 0
  light : ∀ u, 1 ≤ sz u → ValleyVector.light θ a (fun A => u A / Real.sqrt (sz u)) (Φ u) = (σ : ℂ) • Φ u

theorem cut_le (t : ℝ) : 0 ≤ cut t ∧ cut t ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem direction_val {n : ℝ} (hn : 0 < n) (x : P) : (fun A => val n x A / Real.sqrt (sz (val n x))) = fun A => co x 1 A / Real.sqrt (pp x) := by
  funext A
  have h1 : Real.sqrt (sz (val n x)) = (n ^ 4)⁻¹ * Real.sqrt (pp x) := by
    rw [sz_val, Real.sqrt_mul (by positivity), show (n ^ 8)⁻¹ = ((n ^ 4)⁻¹) ^ 2 by rw [inv_pow, ← pow_mul], Real.sqrt_sq (by positivity)]
  rw [h1]
  unfold val
  exact mul_div_mul_left _ _ (by positivity)

/-- **The charge of a trial function.** -/
theorem trial_charge {θ : Fin 16 → Fin 3 → (E →L[ℂ] E)} (h : ∀ b A (y : E), ‖θ b A y‖ ≤ ‖y‖) (α : Fin 16) {σ B C : ℝ} {Φ : (Fin 3 → ℝ) → E} (hΦ : Good θ (cl α) σ B Φ)
    (hC : ∀ t, |deriv cut t| ≤ C) {n k : ℝ} (hn : 2 ≤ n) {x : P} (hx : shell n x) :
    ‖chargeAt θ α (fun i A => fderiv ℝ (trial n k Φ) x (EuclideanSpace.single (i, A) 1)) (co x) (trial n k Φ x) - ((k * (sg α : ℝ) * σ / Real.sqrt 2 : ℝ) : ℂ) • trial n k Φ x‖ ≤
      (10260 * B + 108 * C * B) * ((1 + gg x) * Real.exp (-gg x)) / n := by
  have h1 := shell_one hn hx
  have hn0 : 0 < n := by linarith
  have hg := gg_nonneg x
  have hs : 0 < Real.sqrt (pp x) := Real.sqrt_pos.mpr (by linarith)
  have hq : Real.sqrt (pp x) * Real.sqrt (pp x) = pp x := Real.mul_self_sqrt (by linarith)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hΦ.bound 0)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hsz : 1 ≤ sz (val n x) := by rw [sz_val, le_inv_mul_iff₀ (by positivity)]; linarith [hx.1]
  have he : 0 < Real.exp (-gg x) := Real.exp_pos _
  have hamp : ‖amp n k x‖ ≤ Real.exp (-gg x) := by
    rw [amp_norm]; exact mul_le_of_le_one_right he.le (cut_le _).2
  have hy : ‖trial n k Φ x‖ ≤ Real.exp (-gg x) * B := by
    unfold trial; rw [norm_smul]; exact mul_le_mul hamp (hΦ.bound _) (norm_nonneg _) he.le
  let q : Fin 3 → ℝ := fun A => co x 1 A / Real.sqrt (pp x)
  let r : Fin 9 → Fin 3 → E := fun i A => (if i = 1 then -(dgg x 1 A : ℂ) • trial n k Φ x else 0) +
      ((wave k x * ((deriv cut (zz x / n ^ 2) * ((if i = 1 then 0 else 2 * co x i A) / n ^ 2) : ℝ) : ℂ)) • Φ (val n x) + amp n k x • fderiv ℝ Φ (val n x) (fun B => (n ^ 4)⁻¹ * dir i A 1 B))
  have hD : ∀ i A, fderiv ℝ (trial n k Φ) x (EuclideanSpace.single (i, A) 1) = (I * ((if i = 1 then k * (co x 1 A / Real.sqrt (pp x)) else 0 : ℝ) : ℂ) - (dgg x i A : ℂ)) • trial n k Φ x +
      ((wave k x * ((deriv cut (zz x / n ^ 2) * ((if i = 1 then 0 else 2 * co x i A) / n ^ 2) : ℝ) : ℂ)) • Φ (val n x) + amp n k x • fderiv ℝ Φ (val n x) (fun B => (n ^ 4)⁻¹ * dir i A 1 B)) :=
    fun i A => fderiv_ray x i A ((trial_contDiff n k hΦ.smooth).differentiable (by simp)).differentiableAt (trial_ray i A hΦ.smooth h1)
  have hdir := direction_val hn0 x
  have key := charge_valley (θ := θ) h α (x := co x) (q := q) (ρ := Real.sqrt (pp x)) (k := k) (σ := σ) (y := trial n k Φ x)
    (D := fun i A => fderiv ℝ (trial n k Φ) x (EuclideanSpace.single (i, A) 1)) (r := r)
    (by simp only [q, div_pow]; rw [← add_div, ← add_div, Real.sq_sqrt (by linarith)]
        have e1 : co x 1 0 ^ 2 + co x 1 1 ^ 2 + co x 1 2 ^ 2 = pp x := by unfold pp; rw [Fin.sum_univ_three]
        rw [e1, div_self (by linarith)])
    (by funext A; simp only [q]; field_simp)
    (fun b m hm => by
      have a1 := hΦ.cond _ hsz b m
      have a2 : ∀ A, val n x A / Real.sqrt (sz (val n x)) = q A := fun A => congrFun hdir A
      rw [a2, a2, a2, hdir] at a1
      unfold trial
      rw [map_smul, a1 hm, smul_zero])
    (by
      have a1 := hΦ.light _ hsz
      rw [hdir] at a1
      unfold trial
      rw [map_smul, a1, smul_comm])
    (fun A => by
      rw [hD]; simp only [r, q, ite_true]; module)
    (fun j hj A => by
      have a1 : dgg x j A = -(Real.sqrt 2 * Real.sqrt (pp x) * cr q (cr q (co x j)) A) := by
        have a2 : cr (co x 1) (cr (co x 1) (co x j)) A = pp x * cr q (cr q (co x j)) A := by
          rw [← hq]
          simp only [q]
          fin_cases A <;> simp [cr] <;> field_simp
        have a3 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have a4 : (0 : ℝ) < Real.sqrt 2 := by positivity
        unfold dgg
        rw [ite_eq_right hj, sub_zero, dcc_transverse x j A hj, a2, div_eq_iff (by positivity)]
        linear_combination (-cr q (cr q (co x j)) A * Real.sqrt (pp x) * Real.sqrt (pp x)) * (-a3) + 2 * cr q (cr q (co x j)) A * hq
      rw [hD, a1]; simp only [r, ite_eq_right hj]; push_cast; module)
  refine key.trans ?_
  have hr : ∀ i A, ‖r i A‖ ≤ (218 * B + 4 * C * B) * ((1 + gg x) * Real.exp (-gg x)) / n := fun i A => by
    have b1 : ‖(if i = 1 then -(dgg x 1 A : ℂ) • trial n k Φ x else 0)‖ ≤ 217 * (1 + gg x) / n * (Real.exp (-gg x) * B) := by
      split_ifs
      · rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (size_dgg hn hx A) hy (norm_nonneg _) (by positivity)
      · rw [norm_zero]; positivity
    have b2 : ‖(wave k x * ((deriv cut (zz x / n ^ 2) * ((if i = 1 then 0 else 2 * co x i A) / n ^ 2) : ℝ) : ℂ)) • Φ (val n x)‖ ≤ Real.exp (-gg x) * (C * (4 / n)) * B := by
      have c1 : |(if i = 1 then 0 else 2 * co x i A) / n ^ 2| ≤ 4 / n := by
        rw [abs_div, abs_of_pos (by positivity : 0 < n ^ 2), div_le_div_iff₀ (by positivity) hn0]
        split_ifs with hi
        · rw [abs_zero, zero_mul]; positivity
        · rw [abs_mul, abs_two]; nlinarith [size_z hn hx hi A]
      rw [norm_smul, norm_mul, wave_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (hC _) c1 (abs_nonneg _) hC0) he.le) (hΦ.bound _) (norm_nonneg _) (by positivity)
    have b3 : ‖amp n k x • fderiv ℝ Φ (val n x) (fun B => (n ^ 4)⁻¹ * dir i A 1 B)‖ ≤ Real.exp (-gg x) * (B * (1 / n)) := by
      have c1 : ‖(fun B => (n ^ 4)⁻¹ * dir i A 1 B : Fin 3 → ℝ)‖ ≤ 1 / n := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun B => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < (n ^ 4)⁻¹)]
        have c2 : |dir i A 1 B| ≤ 1 := by unfold dir; split_ifs <;> simp
        have c3 : (n ^ 4)⁻¹ ≤ 1 / n := by
          rw [one_div]; exact inv_anti₀ hn0 (le_self_pow₀ (by linarith) (by norm_num))
        exact (mul_le_mul c3 c2 (abs_nonneg _) (by positivity)).trans (le_of_eq (mul_one _))
      rw [norm_smul]
      exact mul_le_mul hamp ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hΦ.bound' _) c1 (norm_nonneg _) hB)) (norm_nonneg _) he.le
    simp only [r]
    refine (norm_add_le _ _).trans ((add_le_add b1 ((norm_add_le _ _).trans (add_le_add b2 b3))).trans ?_)
    have d1 : Real.exp (-gg x) * (C * (4 / n)) * B ≤ (4 * C * B) * ((1 + gg x) * Real.exp (-gg x)) / n := by
      rw [show Real.exp (-gg x) * (C * (4 / n)) * B = (4 * C * B) * (1 * Real.exp (-gg x)) / n by ring]
      gcongr; linarith
    have d2 : Real.exp (-gg x) * (B * (1 / n)) ≤ B * ((1 + gg x) * Real.exp (-gg x)) / n := by
      rw [show Real.exp (-gg x) * (B * (1 / n)) = B * (1 * Real.exp (-gg x)) / n by ring]
      gcongr; linarith
    calc _ ≤ 217 * (1 + gg x) / n * (Real.exp (-gg x) * B) + ((4 * C * B) * ((1 + gg x) * Real.exp (-gg x)) / n + B * ((1 + gg x) * Real.exp (-gg x)) / n) := add_le_add le_rfl (add_le_add d1 d2)
      _ = _ := by ring
  have hp : ∀ i j, (if i ≠ (1 : Fin 9) ∧ j ≠ (1 : Fin 9) then (∑ A, |cr (co x i) (co x j) A|) * ‖trial n k Φ x‖ else 0) ≤ 54 * B * ((1 + gg x) * Real.exp (-gg x)) / n := fun i j => by
    split_ifs with hij
    · have c1 : ∑ A, |cr (co x i) (co x j) A| ≤ 54 * (1 + gg x) / n := by
        rw [Fin.sum_univ_three]
        have c2 := fun A => size_cross hn hx hij.1 hij.2 A
        have c3 : 54 * (1 + gg x) / n = 18 * (1 + gg x) / n + 18 * (1 + gg x) / n + 18 * (1 + gg x) / n := by ring
        rw [c3]; exact add_le_add (add_le_add (c2 0) (c2 1)) (c2 2)
      refine (mul_le_mul c1 hy (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    · positivity
  refine (add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun A _ => hr i A) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

#print axioms size_cross
#print axioms size_dgg
#print axioms trial_charge
end
end FCP.ValleyTrial
