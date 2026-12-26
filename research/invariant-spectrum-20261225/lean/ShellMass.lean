import Mathlib

/-! LOCAL CANDIDATE, not qualified. Norm comparison for the trial functions, by scaling alone.

`g ≥ 0` is a continuous function on a finite-dimensional space with `g (2 x) = 8 g x`. `mass j` is the integral of `exp (-2 g)` over the shell `2^j ≤ |x| < 2^(j+1)`.
If `mass j ≥ c ρ^j`, then for arbitrarily large `j` the two previous shells together carry at most `C` times the mass of shell `j`, with `C = 4 / ρ²`.
Integrals of `(1 + g)^4 exp (-2 g)` over shell `j + 1` are at most `16 · 2^d` times the mass of shell `j`. -/
set_option autoImplicit false

namespace FCP.ShellMass
noncomputable section
open Filter Topology MeasureTheory

/-- **Good shells.** A sequence that does not decay faster than `ρ^j` does not lose a fixed large factor at every step. -/
theorem good_index {a : ℕ → ℝ} {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (h : ∀ j, c * ρ ^ j ≤ a j) (J : ℕ) : ∃ j ≥ J, a j + a (j + 1) ≤ 4 / ρ ^ 2 * a (j + 2) := by
  by_contra hno
  push Not at hno
  have ha : ∀ j, 0 < a j := fun j => lt_of_lt_of_le (by positivity) (h j)
  have h1 : ∀ j ≥ J, a (j + 2) ≤ ρ ^ 2 / 4 * (a j + a (j + 1)) := fun j hj => by
    have h2 := (hno j hj).le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have h2 : ∀ k, max (a (J + 2 * k)) (a (J + 2 * k + 1)) ≤ (ρ ^ 2 / 2) ^ k * max (a J) (a (J + 1)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      set m := max (a (J + 2 * k)) (a (J + 2 * k + 1)) with hm
      have hm0 : 0 < m := lt_of_lt_of_le (ha _) (le_max_left _ _)
      have h3 : a (J + 2 * k + 2) ≤ ρ ^ 2 / 2 * m := by
        have h4 := h1 (J + 2 * k) (by omega)
        have h5 : a (J + 2 * k) + a (J + 2 * k + 1) ≤ 2 * m := by linarith [le_max_left (a (J + 2 * k)) (a (J + 2 * k + 1)), le_max_right (a (J + 2 * k)) (a (J + 2 * k + 1))]
        nlinarith [sq_nonneg ρ]
      have hr : ρ ^ 2 / 2 ≤ 1 := by nlinarith
      have h6 : a (J + 2 * k + 3) ≤ ρ ^ 2 / 2 * m := by
        have h4 := h1 (J + 2 * k + 1) (by omega)
        have h7 : a (J + 2 * k + 2) ≤ m := h3.trans (by nlinarith)
        have h5 : a (J + 2 * k + 1) + a (J + 2 * k + 2) ≤ 2 * m := by linarith [le_max_right (a (J + 2 * k)) (a (J + 2 * k + 1))]
        have h8 : a (J + 2 * k + 1 + 2) ≤ ρ ^ 2 / 4 * (2 * m) := h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
        calc a (J + 2 * k + 3) ≤ ρ ^ 2 / 4 * (2 * m) := h8
          _ = _ := by ring
      have h9 : max (a (J + 2 * (k + 1))) (a (J + 2 * (k + 1) + 1)) ≤ ρ ^ 2 / 2 * m := max_le (by rw [show J + 2 * (k + 1) = J + 2 * k + 2 by ring]; exact h3) (by rw [show J + 2 * (k + 1) + 1 = J + 2 * k + 3 by ring]; exact h6)
      calc _ ≤ ρ ^ 2 / 2 * m := h9
        _ ≤ ρ ^ 2 / 2 * ((ρ ^ 2 / 2) ^ k * max (a J) (a (J + 1))) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by rw [pow_succ]; ring
  -- compare with the lower bound
  have h3 : ∀ k : ℕ, c * ρ ^ J ≤ (1 / 2 : ℝ) ^ k * max (a J) (a (J + 1)) := fun k => by
    have h4 := (h (J + 2 * k)).trans ((le_max_left _ _).trans (h2 k))
    have e1 : c * ρ ^ (J + 2 * k) = (c * ρ ^ J) * (ρ ^ 2) ^ k := by rw [pow_add, pow_mul]; ring
    have e2 : (ρ ^ 2 / 2) ^ k * max (a J) (a (J + 1)) = ((1 / 2 : ℝ) ^ k * max (a J) (a (J + 1))) * (ρ ^ 2) ^ k := by rw [div_pow, div_pow, one_pow]; ring
    rw [e1, e2] at h4
    exact le_of_mul_le_mul_right h4 (by positivity)
  have h4 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * max (a J) (a (J + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const (max (a J) (a (J + 1)))
  have h5 := ge_of_tendsto' h4 h3
  have : 0 < c * ρ ^ J := by positivity
  linarith

/-- `(1 + t)^4 exp (-t) ≤ 16`. -/
theorem weight_four {t : ℝ} (ht : 0 ≤ t) : (1 + t) ^ 4 * Real.exp (-t) ≤ 16 := by
  have h1 := Real.add_one_le_exp ((t - 3) / 4)
  have h2 : (1 + t) / 4 ≤ Real.exp ((t - 3) / 4) := by linarith
  have h3 : ((1 + t) / 4) ^ 4 ≤ Real.exp ((t - 3) / 4) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
  rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * ((t - 3) / 4) = t + -3 by push_cast; ring, Real.exp_add] at h3
  have h4 : Real.exp (-3) ≤ 1 / 16 := by
    have h5 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h6 : (16 : ℝ) ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h5 3
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h6
  have h7 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h8 := Real.exp_pos t
  have h9 : (1 + t) ^ 4 ≤ 16 * Real.exp t := by
    have : ((1 + t) / 4) ^ 4 = (1 + t) ^ 4 / 256 := by ring
    rw [this] at h3; nlinarith
  calc (1 + t) ^ 4 * Real.exp (-t) ≤ 16 * Real.exp t * Real.exp (-t) := mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le
    _ = 16 := by rw [mul_assoc, h7, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The shell `2^j ≤ |x| < 2^(j+1)`. -/
def shell (j : ℕ) : Set E := {x | (2 : ℝ) ^ j ≤ ‖x‖ ∧ ‖x‖ < 2 ^ (j + 1)}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shell_measurable (j : ℕ) : MeasurableSet (shell (E := E) j) := (isClosed_le continuous_const continuous_norm).measurableSet.inter (isOpen_lt continuous_norm continuous_const).measurableSet

def mass (g : E → ℝ) (j : ℕ) : ℝ := ∫ x in shell j, Real.exp (-(2 * g x))

variable {g : E → ℝ}

theorem integrable_shell {f : E → ℝ} (hf : ContinuousOn f {0}ᶜ) (j : ℕ) : IntegrableOn f (shell j) := by
  have hK : IsCompact (Metric.closedBall (0 : E) (2 ^ (j + 1)) ∩ {x | (2 : ℝ) ^ j ≤ ‖x‖}) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  refine (ContinuousOn.integrableOn_compact hK (hf.mono fun x hx h0 => ?_)).mono_set fun x hx => ⟨mem_closedBall_zero_iff.mpr hx.2.le, hx.1⟩
  have h1 : (2 : ℝ) ^ j ≤ ‖x‖ := hx.2
  rw [Set.mem_singleton_iff.mp h0, norm_zero] at h1
  exact absurd h1 (not_le.mpr (by positivity))

/-- **Moments.** The weight `(1 + g)^4 exp (-2 g)` on shell `j + 1` costs a factor `16 · 2^d` against the mass of shell `j`. -/
theorem moment_le (hg : ContinuousOn g {0}ᶜ) (h0 : ∀ x, 0 ≤ g x) (h2 : ∀ x, g ((2 : ℝ) • x) = 8 * g x) (j : ℕ) :
    ∫ x in shell j.succ, (1 + g x) ^ 4 * Real.exp (-(2 * g x)) ≤ 16 * 2 ^ Module.finrank ℝ E * mass g j := by
  have hc1 : ContinuousOn (fun x => (1 + g x) ^ 4 * Real.exp (-(2 * g x))) {0}ᶜ := ((continuousOn_const.add hg).pow 4).mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hg).neg)
  have hc2 : ContinuousOn (fun x => 16 * Real.exp (-g x)) {0}ᶜ := continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hg.neg)
  have h3 : ∫ x in shell j.succ, (1 + g x) ^ 4 * Real.exp (-(2 * g x)) ≤ ∫ x in shell j.succ, 16 * Real.exp (-g x) :=
    setIntegral_mono (integrable_shell hc1 _) (integrable_shell hc2 _) fun x => by
      have h4 := mul_le_mul_of_nonneg_right (weight_four (h0 x)) (Real.exp_pos (-g x)).le
      calc (1 + g x) ^ 4 * Real.exp (-(2 * g x)) = (1 + g x) ^ 4 * Real.exp (-g x) * Real.exp (-g x) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := h4
  have h5 : ∫ x in shell j.succ, 16 * Real.exp (-g x) = 2 ^ Module.finrank ℝ E * ∫ x in shell j, 16 * Real.exp (-(8 * g x)) := by
    rw [← integral_indicator (shell_measurable _), ← integral_indicator (shell_measurable _)]
    have h6 := Measure.integral_comp_smul (volume : Measure E) (fun x => (shell j.succ).indicator (fun x => 16 * Real.exp (-g x)) x) (2 : ℝ)
    have h7 : (fun x : E => (shell j.succ).indicator (fun x => 16 * Real.exp (-g x)) ((2 : ℝ) • x)) = (shell j).indicator fun x => 16 * Real.exp (-(8 * g x)) := by
      funext x
      have h8 : (2 : ℝ) • x ∈ shell j.succ ↔ x ∈ shell (E := E) j := by
        unfold shell
        simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_ofNat, Nat.succ_eq_add_one, pow_succ]
        constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
      by_cases hx : x ∈ shell (E := E) j
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h8.mpr hx), h2]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx (h8.mp h)]
    rw [h7, smul_eq_mul, abs_of_pos (by positivity)] at h6
    rw [h6, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hc3 : ContinuousOn (fun x => 16 * Real.exp (-(8 * g x))) {0}ᶜ := continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hg).neg)
  have hc4 : ContinuousOn (fun x => 16 * Real.exp (-(2 * g x))) {0}ᶜ := continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hg).neg)
  have h6 : ∫ x in shell j, 16 * Real.exp (-(8 * g x)) ≤ 16 * mass g j := by
    unfold mass
    rw [← integral_const_mul]
    exact setIntegral_mono (integrable_shell hc3 _) (integrable_shell hc4 _) fun x => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h0 x])) (by norm_num)
  rw [h5] at h3
  calc _ ≤ 2 ^ Module.finrank ℝ E * ∫ x in shell j, 16 * Real.exp (-(8 * g x)) := h3
    _ ≤ 2 ^ Module.finrank ℝ E * (16 * mass g j) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

/-- **Lower bound for the mass**, from balls of radius `2^(-j)` on which `g ≤ B`. -/
theorem mass_lower [Nontrivial E] (hg : ContinuousOn g {0}ᶜ) {B : ℝ} (p : ℕ → E) (hp : ∀ j, Metric.ball (p j) ((1 / 2 : ℝ) ^ j) ⊆ shell (j + 1)) (hB : ∀ j, ∀ x ∈ Metric.ball (p j) ((1 / 2 : ℝ) ^ j), g x ≤ B) (j : ℕ) :
    Real.exp (-(2 * B)) * (volume : Measure E).real (Metric.ball (0 : E) 1) * ((1 / 2 : ℝ) ^ Module.finrank ℝ E) ^ j ≤ mass g (j + 1) := by
  have hc : ContinuousOn (fun x => Real.exp (-(2 * g x))) {0}ᶜ := Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hg).neg
  have h1 : ∫ x in Metric.ball (p j) ((1 / 2 : ℝ) ^ j), Real.exp (-(2 * B)) ≤ ∫ x in Metric.ball (p j) ((1 / 2 : ℝ) ^ j), Real.exp (-(2 * g x)) :=
    setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne)) ((integrable_shell hc _).mono_set (hp j)) measurableSet_ball fun x hx => Real.exp_le_exp.mpr (by linarith [hB j x hx])
  have h2 : ∫ x in Metric.ball (p j) ((1 / 2 : ℝ) ^ j), Real.exp (-(2 * g x)) ≤ mass g (j + 1) :=
    setIntegral_mono_set (integrable_shell hc _) (Eventually.of_forall fun x => (Real.exp_pos _).le) (hp j).eventuallyLE
  rw [setIntegral_const, smul_eq_mul] at h1
  have h3 : (volume : Measure E).real (Metric.ball (p j) ((1 / 2 : ℝ) ^ j)) = ((1 / 2 : ℝ) ^ j) ^ Module.finrank ℝ E * (volume : Measure E).real (Metric.ball (0 : E) 1) := by
    rw [Measure.real, Measure.addHaar_ball _ _ (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl
  rw [h3] at h1
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  rw [← pow_mul, ← pow_mul, mul_comm j]; ring

#print axioms good_index
#print axioms moment_le
#print axioms mass_lower
end
end FCP.ShellMass
