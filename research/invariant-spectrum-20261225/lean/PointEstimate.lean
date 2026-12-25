import FilterCalc

/-! LOCAL CANDIDATE, not qualified. Obligation S8: **the pointwise estimate**, at every `x` with `‖x‖ ≥ 1`.

`F = c(r) e^{-G} Z`. If `|c| ≤ 1`, `|c'| ≤ c₁`, `|c'' + 2κ c| ≤ c₂` at `r = ‖x‖`, then
`‖(-½Δ + V + f x - κ) F x‖ ≤ e^{-G}(1+G)² ( ½ c₂ S + (S (448 c₁ + 13988) + 2 cP)/√r )`.
`S` bounds the filtered vector, `cP` its distance to the lowest level relative to the distance to rank one. The bound holds in all directions of space and colour. -/
set_option autoImplicit false

namespace FCP.PointEstimate
noncomputable section
open LineCalc PotentialCalc PhaseCalc FilterCalc FieldBound PairLevels Finset Polynomial
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

/-! ### Scalar bounds. -/

theorem V_G {x : B} (hx : x ≠ 0) : V x = 2 * μ * (G x * ‖x‖) := by
  have hr := norm_ne_zero_iff.mpr hx
  unfold G
  have h : 2 * μ * (μ * (V x / ‖x‖) * ‖x‖) = 2 * (μ * μ) * V x := by field_simp
  rw [h, μ_sq]; ring

theorem μ_le : μ ≤ 3 / 4 := by nlinarith [μ_sq, μ_pos]

theorem sum_G₁ {x : B} (hx : x ≠ 0) : ∑ p, |G₁ p x| ≤ 9 * Real.sqrt ‖x‖ * (1 + G x) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hg := G_nonneg x
  have h1 : (∑ p, |G₁ p x|) ^ 2 ≤ 27 * (2 * V x) := by
    refine (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun p => |G₁ p x|)).trans ?_
    simp only [sq_abs]
    rw [G_gradient hx, card_ι]
    have := (ρ_bound hx).1
    push_cast; linarith
  refine (abs_le_of_sq_le_sq' (h1.trans ?_) (by positivity)).2
  rw [V_G hx, mul_pow, mul_pow, Real.sq_sqrt hr.le]
  have h2 : 27 * (2 * (2 * μ * (G x * ‖x‖))) ≤ 81 * (G x * ‖x‖) := by nlinarith [mul_nonneg hg hr.le, μ_le]
  nlinarith [mul_nonneg hg hr.le, sq_nonneg (G x), mul_nonneg (sq_nonneg (G x)) hr.le]

theorem gap_le {x : B} (hx : x ≠ 0) : ‖x‖ * (Real.sqrt (V x) / ‖x‖ ^ 2) ≤ 2 * (1 + G x) / Real.sqrt ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hg := G_nonneg x
  have hs := Real.sqrt_pos.mpr hr
  have hs2 := Real.sq_sqrt hr.le
  have h1 : Real.sqrt (V x) ≤ 2 * Real.sqrt ‖x‖ * (1 + G x) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [V_G hx, mul_pow, mul_pow, hs2]
    nlinarith [mul_nonneg hg hr.le, μ_le, mul_nonneg (sq_nonneg (G x)) hr.le]
  calc ‖x‖ * (Real.sqrt (V x) / ‖x‖ ^ 2) = Real.sqrt (V x) / ‖x‖ := by field_simp
    _ ≤ 2 * Real.sqrt ‖x‖ * (1 + G x) / ‖x‖ := div_le_div_of_nonneg_right h1 hr.le
    _ = _ := by rw [div_eq_div_iff hr.ne' hs.ne']; nlinarith [hs2]

variable {c c' c'' : ℝ → ℂ} {c₁ c₂ κ : ℝ}

/-- The scalar factor. -/
theorem scalar_bound {x : B} (h1 : 1 ≤ ‖x‖) (hc : ‖c ‖x‖‖ ≤ 1) (hc' : ‖c' ‖x‖‖ ≤ c₁) (hc'' : ‖c'' ‖x‖ + (2 * κ) • c ‖x‖‖ ≤ c₂) :
    ‖-(1 / 2 : ℝ) • ∑ p, u₂ c c' c'' p x + (V x - 16 * μ * ‖x‖ - κ) • u c x‖ ≤ Real.exp (-G x) * (1 + G x) ^ 2 * (1 / 2 * c₂ + (16 * c₁ + 20) / Real.sqrt ‖x‖) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : 0 < ‖x‖ := by linarith
  have hg := G_nonneg x
  have hs := Real.sqrt_pos.mpr hr
  have hs1 : 1 ≤ Real.sqrt ‖x‖ := Real.one_le_sqrt.mpr h1
  have hs2 := Real.mul_self_sqrt hr.le
  have hc1 : 0 ≤ c₁ := (norm_nonneg _).trans hc'
  have hc2 : 0 ≤ c₂ := (norm_nonneg _).trans hc''
  have q1 : 1 / ‖x‖ ≤ 1 / Real.sqrt ‖x‖ := one_div_le_one_div_of_le hs (by nlinarith)
  have q2 : 1 / ‖x‖ ^ 2 ≤ 1 / Real.sqrt ‖x‖ := one_div_le_one_div_of_le hs (by nlinarith)
  obtain ⟨ρ0, ρ1⟩ := ρ_bound hx
  rw [scalar_identity κ hx, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have a1 : ‖-(1 / 2 : ℝ) • (c'' ‖x‖ + (2 * κ) • c ‖x‖)‖ ≤ 1 / 2 * c₂ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]; linarith
  have a2 : ‖(-(13 / ‖x‖) + 3 * G x / ‖x‖) • c' ‖x‖‖ ≤ (13 + 3 * G x) * (1 / Real.sqrt ‖x‖) * c₁ := by
    rw [norm_smul]
    refine mul_le_mul ?_ hc' (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← add_div, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left q1 (by positivity)
  have a3 : ‖(ρ x - 16 * G x / ‖x‖ ^ 2) • c ‖x‖‖ ≤ (7 / 2 * G x ^ 2 + 16 * G x) * (1 / Real.sqrt ‖x‖) := by
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hc).trans ?_
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_of_nonneg ρ0, Real.norm_of_nonneg (by positivity)]
    calc ρ x + 16 * G x / ‖x‖ ^ 2 ≤ 7 / 2 * G x ^ 2 / ‖x‖ ^ 2 + 16 * G x / ‖x‖ ^ 2 := by linarith
      _ = (7 / 2 * G x ^ 2 + 16 * G x) * (1 / ‖x‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left q2 (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add a1 a2)) a3).trans ?_)
  have hq : 0 ≤ 1 / Real.sqrt ‖x‖ := by positivity
  have b1 : 1 / 2 * c₂ ≤ (1 + G x) ^ 2 * (1 / 2 * c₂) := le_mul_of_one_le_left (by positivity) (by nlinarith)
  have b2 : (13 + 3 * G x) * c₁ ≤ (1 + G x) ^ 2 * (16 * c₁) := by nlinarith [mul_nonneg hg hc1, mul_nonneg (sq_nonneg (G x)) hc1]
  have b3 : 7 / 2 * G x ^ 2 + 16 * G x ≤ (1 + G x) ^ 2 * 20 := by nlinarith [sq_nonneg (G x)]
  calc _ = 1 / 2 * c₂ + ((13 + 3 * G x) * c₁ + (7 / 2 * G x ^ 2 + 16 * G x)) * (1 / Real.sqrt ‖x‖) := by ring
    _ ≤ (1 + G x) ^ 2 * (1 / 2 * c₂) + ((1 + G x) ^ 2 * (16 * c₁) + (1 + G x) ^ 2 * 20) * (1 / Real.sqrt ‖x‖) := by gcongr
    _ = _ := by ring

/-- The first derivatives of the scalar factor. -/
theorem sum_u₁ {x : B} (h1 : 1 ≤ ‖x‖) (hc : ‖c ‖x‖‖ ≤ 1) (hc' : ‖c' ‖x‖‖ ≤ c₁) : ∑ p, ‖u₁ c c' p x‖ ≤ Real.exp (-G x) * (27 * c₁ + 9 * Real.sqrt ‖x‖ * (1 + G x)) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : 0 < ‖x‖ := by linarith
  have h : ∀ p, ‖u₁ c c' p x‖ ≤ Real.exp (-G x) * (c₁ + |G₁ p x|) := fun p => by
    unfold u₁
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (Real.exp_pos _).le
    · rw [norm_smul, norm_div, norm_norm, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (coord_le x p) hr.le)).trans hc'
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hc
  refine (sum_le_sum fun p _ => h p).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, card_ι, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (by push_cast; exact le_rfl) (sum_G₁ hx)) (Real.exp_pos _).le

/-! ### The vector function. -/
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The trial function. -/
def F (c : ℝ → ℂ) (Z : B → E) (x : B) : E := u c x • Z x

set_option maxHeartbeats 1600000 in
theorem estimate [Nontrivial E] {K : Fin 3 → Fin 9 → E →L[ℂ] E} (hK : ∀ a i v, ‖K a i v‖ ≤ 16 * ‖v‖) {f : B → E →L[ℝ] E} (hf : ∀ x v, f x v = μ • ∑ a, ∑ i, x (i, a) • K a i v)
    (s : E) {q : ℝ} (hq : ∀ x ≠ 0, ‖aeval (T f x) ((X - C (-((16 : ℕ) * μ))) * Levels.filter μ 16) s‖ ≤ q * (Real.sqrt (V x) / ‖x‖ ^ 2)) (hq0 : 0 ≤ q)
    (d1 : ∀ r > 0, HasDerivAt c (c' r) r) (d2 : ∀ r > 0, HasDerivAt c' (c'' r) r) :
    ∃ F₁ F₂ : Fin 9 × Fin 3 → B → E, D2 (F c fun x => aeval (T f x) (Levels.filter μ 16) s) F₁ F₂ ∧
      ∀ x : B, 1 ≤ ‖x‖ → ‖c ‖x‖‖ ≤ 1 → ‖c' ‖x‖‖ ≤ c₁ → ‖c'' ‖x‖ + (2 * κ) • c ‖x‖‖ ≤ c₂ →
        ‖-(1 / 2 : ℝ) • ∑ p, F₂ p x + V x • F c (fun x => aeval (T f x) (Levels.filter μ 16) s) x + f x (F c (fun x => aeval (T f x) (Levels.filter μ 16) s) x) - κ • F c (fun x => aeval (T f x) (Levels.filter μ 16) s) x‖
          ≤ Real.exp (-G x) * (1 + G x) ^ 2 * (1 / 2 * c₂ * size ‖s‖ + (size ‖s‖ * (448 * c₁ + 13988) + 2 * q) / Real.sqrt ‖x‖) := by
  obtain ⟨hsum, hA, hb, -, -⟩ := field_package hK hf
  obtain ⟨Z₁, Z₂, h1, h2⟩ := filtered_calc hsum hb (fun p => (hA p).trans (by linarith [μ_le])) s
  let β : ℂ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ
  refine ⟨_, _, (u_D2 d1 d2).bilin β h1, fun x hx1 hc hc' hc'' => ?_⟩
  have hx : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : 0 < ‖x‖ := by linarith
  have hg := G_nonneg x
  have hs := Real.sqrt_pos.mpr hr
  have hs1 : 1 ≤ Real.sqrt ‖x‖ := Real.one_le_sqrt.mpr hx1
  have hs2 := Real.mul_self_sqrt hr.le
  have hc1 : 0 ≤ c₁ := (norm_nonneg _).trans hc'
  have hc2 : 0 ≤ c₂ := (norm_nonneg _).trans hc''
  obtain ⟨z0, zp⟩ := h2 x hx
  set Z := aeval (T f x) (Levels.filter μ 16) s with hZ
  have hS : 0 ≤ size ‖s‖ := (norm_nonneg _).trans z0
  -- the field on the trial function
  have hlin : ∀ (z : ℂ) (v : E), f x (z • v) = z • f x v := fun z v => by
    rw [hf, hf, smul_comm z μ]
    congr 1
    rw [smul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [smul_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_comm]
  have hT : f x Z = ‖x‖ • T f x Z := by
    unfold FilterCalc.T; rw [_root_.smul_apply, smul_smul, mul_one_div_cancel hr.ne', one_smul]
  have hW : aeval (T f x) ((X - C (-((16 : ℕ) * μ))) * Levels.filter μ 16) s = T f x Z + (16 * μ) • Z := by
    rw [map_mul, map_sub, aeval_X, aeval_C, mul_apply_eq_comp, _root_.sub_apply, ← hZ, Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self]
    push_cast; module
  set W := aeval (T f x) ((X - C (-((16 : ℕ) * μ))) * Levels.filter μ 16) s with hWdef
  have hWn := hq x hx
  have hF : F c (fun x => aeval (T f x) (Levels.filter μ 16) s) x = u c x • Z := rfl
  have hβ : ∀ (z : ℂ) (v : E), β z v = z • v := fun _ _ => rfl
  have split : -(1 / 2 : ℝ) • ∑ p, (β (u₂ c c' c'' p x) Z + (2 : ℝ) • β (u₁ c c' p x) (Z₁ p x) + β (u c x) (Z₂ p x)) + V x • (u c x • Z) + f x (u c x • Z) - κ • (u c x • Z) =
      (-(1 / 2 : ℝ) • ∑ p, u₂ c c' c'' p x + (V x - 16 * μ * ‖x‖ - κ) • u c x) • Z - ∑ p, u₁ c c' p x • Z₁ p x - (1 / 2 : ℝ) • (u c x • ∑ p, Z₂ p x) + ‖x‖ • (u c x • W) := by
    rw [hlin, hT, hW]
    simp only [hβ, sum_add_distrib, ← smul_sum, ← sum_smul, add_smul, smul_assoc, smul_add]
    rw [smul_comm (u c x) ‖x‖ (T f x Z), smul_comm (u c x) (16 * μ) Z]
    module
  rw [hF]
  refine (le_of_eq (congrArg norm split)).trans ?_
  have hu : ‖u c x‖ ≤ Real.exp (-G x) := by
    unfold u; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact mul_le_of_le_one_right (Real.exp_pos _).le hc
  have a1 := scalar_bound (c := c) (c' := c') (c'' := c'') hx1 hc hc' hc''
  have b1 : ‖(-(1 / 2 : ℝ) • ∑ p, u₂ c c' c'' p x + (V x - 16 * μ * ‖x‖ - κ) • u c x) • Z‖ ≤ Real.exp (-G x) * (1 + G x) ^ 2 * (1 / 2 * c₂ + (16 * c₁ + 20) / Real.sqrt ‖x‖) * size ‖s‖ := by
    rw [norm_smul]; exact mul_le_mul a1 z0 (norm_nonneg _) (by positivity)
  have b2 : ‖∑ p, u₁ c c' p x • Z₁ p x‖ ≤ Real.exp (-G x) * (1 + G x) ^ 2 * ((432 * c₁ + 144) / Real.sqrt ‖x‖) * size ‖s‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p, ‖u₁ c c' p x • Z₁ p x‖ ≤ ∑ p, ‖u₁ c c' p x‖ * (16 * size ‖s‖ / ‖x‖) := sum_le_sum fun p _ => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (zp p).1 (norm_nonneg _)
      _ = (∑ p, ‖u₁ c c' p x‖) * (16 * size ‖s‖ / ‖x‖) := (sum_mul _ _ _).symm
      _ ≤ Real.exp (-G x) * (27 * c₁ + 9 * Real.sqrt ‖x‖ * (1 + G x)) * (16 * size ‖s‖ / ‖x‖) := mul_le_mul_of_nonneg_right (sum_u₁ hx1 hc hc') (by positivity)
      _ = Real.exp (-G x) * ((432 * c₁ + 144 * Real.sqrt ‖x‖ * (1 + G x)) / ‖x‖) * size ‖s‖ := by ring
      _ ≤ Real.exp (-G x) * ((1 + G x) ^ 2 * ((432 * c₁ + 144) / Real.sqrt ‖x‖)) * size ‖s‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hS
        rw [mul_div_assoc', div_le_div_iff₀ hr hs]
        have t1 : 432 * c₁ * Real.sqrt ‖x‖ ≤ (1 + G x) ^ 2 * (432 * c₁) * ‖x‖ := by
          have : Real.sqrt ‖x‖ ≤ (1 + G x) ^ 2 * ‖x‖ := by nlinarith [mul_nonneg hg hr.le, mul_nonneg (sq_nonneg (G x)) hr.le]
          nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 432 * c₁)]
        have t2 : 144 * Real.sqrt ‖x‖ * (1 + G x) * Real.sqrt ‖x‖ ≤ (1 + G x) ^ 2 * 144 * ‖x‖ := by
          have : 144 * Real.sqrt ‖x‖ * (1 + G x) * Real.sqrt ‖x‖ = 144 * (1 + G x) * ‖x‖ := by rw [← hs2]; ring_nf; rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
          rw [this]; nlinarith [mul_nonneg hg hr.le, mul_nonneg (sq_nonneg (G x)) hr.le]
        nlinarith
      _ = _ := by ring
  have b3 : ‖(1 / 2 : ℝ) • (u c x • ∑ p, Z₂ p x)‖ ≤ Real.exp (-G x) * (1 + G x) ^ 2 * (13824 / Real.sqrt ‖x‖) * size ‖s‖ := by
    have t1 : ‖∑ p, Z₂ p x‖ ≤ 27 * (1024 * size ‖s‖ / ‖x‖ ^ 2) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => (zp p).2).trans ?_)
      rw [sum_const, card_ι, nsmul_eq_mul]; push_cast; exact le_rfl
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc 1 / 2 * (‖u c x‖ * ‖∑ p, Z₂ p x‖) ≤ 1 / 2 * (Real.exp (-G x) * (27 * (1024 * size ‖s‖ / ‖x‖ ^ 2))) := by gcongr
      _ = Real.exp (-G x) * (13824 * (1 / ‖x‖ ^ 2)) * size ‖s‖ := by ring
      _ ≤ Real.exp (-G x) * ((1 + G x) ^ 2 * (13824 * (1 / Real.sqrt ‖x‖))) * size ‖s‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hS
        have q2 : 1 / ‖x‖ ^ 2 ≤ 1 / Real.sqrt ‖x‖ := one_div_le_one_div_of_le hs (by nlinarith)
        exact (mul_le_mul_of_nonneg_left q2 (by norm_num)).trans (le_mul_of_one_le_left (by positivity) (by nlinarith))
      _ = _ := by ring
  have b4 : ‖‖x‖ • (u c x • W)‖ ≤ Real.exp (-G x) * (1 + G x) ^ 2 * (2 * q / Real.sqrt ‖x‖) := by
    rw [norm_smul, norm_smul, norm_norm]
    calc ‖x‖ * (‖u c x‖ * ‖W‖) ≤ ‖x‖ * (Real.exp (-G x) * (q * (Real.sqrt (V x) / ‖x‖ ^ 2))) := by gcongr
      _ = Real.exp (-G x) * (q * (‖x‖ * (Real.sqrt (V x) / ‖x‖ ^ 2))) := by ring
      _ ≤ Real.exp (-G x) * (q * (2 * (1 + G x) / Real.sqrt ‖x‖)) := by gcongr; exact gap_le hx
      _ = Real.exp (-G x) * (1 + G x) * (2 * q / Real.sqrt ‖x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (G x)]) (Real.exp_pos _).le) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3)) b4).trans (le_of_eq ?_))
  ring

#print axioms scalar_bound
#print axioms estimate
end
end FCP.PointEstimate
