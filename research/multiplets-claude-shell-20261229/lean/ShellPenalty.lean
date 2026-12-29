import RankOne
import PointEstimate
import Exponent

/-! LOCAL CANDIDATE, not qualified. **The good-shell lower bound, generic part.** No fermions, no multiplier: `F` is a real function on the unit sphere of `ℝ⁹ ⊗ ℝ³`.

* `near_good`: uniform continuity on the compact sphere. `F ≥ 2a` at `p` gives `F ≥ a` near `p`, at one distance for all `p`.
* `linear_penalty`: a bound `a ≤ F` that holds only for `g ≤ T` is a bound `a − (a/T) g ≤ F` for all `g`.
* `far_lower`: with `RankOne.rank_one`, `F(x/‖x‖) ≥ a − (a/T) G(x)` for all large `‖x‖`.
* `family_lower`, `ratio`: integration over a good shell with `Exponent.lower`, and the comparison of norms.

No derivative, no Lipschitz constant and no choice of a nearest point is used. -/
set_option autoImplicit false

namespace FCP.ShellPenalty
noncomputable section
open LineCalc PotentialCalc PhaseCalc PairLevels PointEstimate ShellMass Exponent Finset MeasureTheory
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

theorem near_good {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {F : E → ℝ} (hc : ContinuousOn F (Metric.sphere 0 1)) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ u ∈ Metric.sphere (0 : E) 1, ∀ p ∈ Metric.sphere (0 : E) 1, 2 * a ≤ F p → ‖u - p‖ ^ 2 < δ ^ 2 → a ≤ F u := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_sphere (0 : E) 1).uniformContinuousOn_of_continuous hc) a ha
  refine ⟨δ, hδ, fun u hu p hp hF hd => ?_⟩
  have h1 := h u hu p hp (by rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hδ.le hd)
  rw [Real.dist_eq, abs_lt] at h1
  linarith [h1.1]

theorem linear_penalty {a T g F : ℝ} (ha : 0 ≤ a) (hT : 0 < T) (hF : 0 ≤ F) (hg : 0 ≤ g) (h : g ≤ T → a ≤ F) : a - a / T * g ≤ F := by
  have h0 := div_nonneg ha hT.le
  by_cases hgT : g ≤ T
  · linarith [h hgT, mul_nonneg h0 hg]
  · have h1 := mul_le_mul_of_nonneg_left (not_le.mp hgT).le h0
    rw [div_mul_cancel₀ a hT.ne'] at h1; linarith

theorem unit_sphere {x : B} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : B) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- **The pointwise bound far out.** `F ≥ 2a` is assumed at the rank-one points only. -/
theorem far_lower {F : B → ℝ} (hc : ContinuousOn F (Metric.sphere 0 1)) (h0 : ∀ u ∈ Metric.sphere (0 : B) 1, 0 ≤ F u) {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hr : ∀ (n : Fin 9 → ℝ) (q : Fin 3 → ℝ), ∑ i, n i ^ 2 = 1 → ∑ b, q b ^ 2 = 1 → 2 * a ≤ F (FrameField.valley 1 n q)) :
    ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ x : B, L₁ ≤ ‖x‖ → a - a / T * G x ≤ F (‖x‖⁻¹ • x) := by
  obtain ⟨δ, hδ, h⟩ := near_good hc ha
  refine ⟨72 * T / δ ^ 2 + 1, by have : 0 ≤ 72 * T / δ ^ 2 := by positivity
                                 linarith, fun x hx => ?_⟩
  have hq : 0 ≤ 72 * T / δ ^ 2 := by positivity
  have h1 : 1 ≤ ‖x‖ := by linarith
  have hr0 : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hr0
  refine linear_penalty ha.le hT (h0 _ (unit_sphere hx0)) (G_nonneg x) fun hG => ?_
  obtain ⟨n, q, hn, hq1, hd⟩ := RankOne.rank_one x hx0
  refine h _ (unit_sphere hx0) _ (mem_sphere_zero_iff_norm.mpr (RankOne.valley_norm n q hn hq1)) (hr n q hn hq1) (lt_of_le_of_lt hd ?_)
  rw [V_eq, V_G hx0, div_lt_iff₀ (by positivity)]
  have h2 : 72 * T < δ ^ 2 * ‖x‖ := by
    have : 72 * T / δ ^ 2 < ‖x‖ := by linarith
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have h3 : ‖x‖ ≤ ‖x‖ ^ 3 := le_self_pow₀ h1 (by norm_num)
  have h4 : μ * G x ≤ T := (mul_le_of_le_one_left (G_nonneg x) (by linarith [μ_le])).trans hG
  calc 36 * (2 * μ * (G x * ‖x‖)) = 72 * (μ * G x) * ‖x‖ := by ring
    _ ≤ 72 * T * ‖x‖ := by gcongr
    _ < δ ^ 2 * ‖x‖ * ‖x‖ := mul_lt_mul_of_pos_right h2 hr0
    _ ≤ δ ^ 2 * ‖x‖ ^ 3 * ‖x‖ := by gcongr
    _ = δ ^ 2 * ‖x‖ ^ 4 := by ring

theorem N₀_pos : 0 < N₀ := by unfold N₀; positivity
theorem R₀_pos : 0 < R₀ := by unfold R₀; positivity

/-- The shell index `j` is good: the condition of `Exponent.good_shell`. -/
def Good (j : ℕ) : Prop := mass (G : B → ℝ) (j + 1) + mass (G : B → ℝ) (j + 2) ≤ R₀ * mass (G : B → ℝ) (j + 3)

/-- **Integration over a good shell.** `U i` is a finite family whose squared norms add up to at least `r^(2k) e^{-2G} F(x/r)` on the shell. The slope is `a/(2 N₀R₀)`, so half of `a` survives. -/
theorem family_lower {ι W : Type*} [NormedAddCommGroup W] (s : Finset ι) {U : ι → B → W} {F : B → ℝ} {a : ℝ} (ha : 0 < a) (k : ℕ) {j : ℕ} (hg : Good j)
    (hi : ∀ i ∈ s, Integrable fun x => ‖U i x‖ ^ 2) (h0 : ∀ u ∈ Metric.sphere (0 : B) 1, 0 ≤ F u)
    (hv : ∀ x ∈ shell (E := B) (j + 3), ‖x‖ ^ (2 * k) * Real.exp (-(2 * G x)) * F (‖x‖⁻¹ • x) ≤ ∑ i ∈ s, ‖U i x‖ ^ 2)
    (hF : ∀ x ∈ shell (E := B) (j + 3), a - a / (2 * N₀ * R₀) * G x ≤ F (‖x‖⁻¹ • x)) :
    ((2 : ℝ) ^ (j + 3)) ^ (2 * k) * (a / 2) * mass (G : B → ℝ) (j + 3) ≤ ∑ i ∈ s, ∫ x, ‖U i x‖ ^ 2 := by
  have hN := N₀_pos
  have hR := R₀_pos
  set Λ : ℝ := ((2 : ℝ) ^ (j + 3)) ^ (2 * k)
  have hΛ0 : 0 < Λ := by positivity
  have hS : ∀ x, ‖Real.sqrt (∑ i ∈ s, ‖U i x‖ ^ 2)‖ ^ 2 = ∑ i ∈ s, ‖U i x‖ ^ 2 := fun x => by
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)]
  have low := lower (Φ := fun x => Real.sqrt (∑ i ∈ s, ‖U i x‖ ^ 2)) (a := Λ * a) (b := Λ * (a / (2 * N₀ * R₀))) (by positivity) hg
    (by simp only [hS]; exact integrable_finsetSum s hi) fun x hx => by
      rw [hS]
      refine le_trans ?_ (hv x hx)
      have hp : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx.1
      have h1 : Λ ≤ ‖x‖ ^ (2 * k) := pow_le_pow_left₀ (by positivity) hx.1 _
      have h2 := h0 _ (unit_sphere (norm_pos_iff.mp hp))
      have he := (Real.exp_pos (-(2 * G x))).le
      calc Real.exp (-(2 * G x)) * (Λ * a - Λ * (a / (2 * N₀ * R₀)) * G x) = Λ * Real.exp (-(2 * G x)) * (a - a / (2 * N₀ * R₀) * G x) := by ring
        _ ≤ Λ * Real.exp (-(2 * G x)) * F (‖x‖⁻¹ • x) := mul_le_mul_of_nonneg_left (hF x hx) (by positivity)
        _ ≤ _ := by gcongr
  simp only [hS] at low
  rw [integral_finsetSum s hi] at low
  refine le_trans (le_of_eq ?_) low
  field_simp; ring

/-- From two bounds by the same mass to a bound of norms. -/
theorem ratio {u f Λ α C m : ℝ} (hu : 0 ≤ u) (hα : 0 ≤ α) (hC : 0 < C) (h1 : Λ ^ 2 * α * m ≤ u ^ 2) (h2 : f ^ 2 ≤ C * m) : Real.sqrt (α / C) * Λ * f ≤ u := by
  refine (abs_le_of_sq_le_sq' ?_ hu).2
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hα hC.le)]
  calc α / C * Λ ^ 2 * f ^ 2 ≤ α / C * Λ ^ 2 * (C * m) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Λ ^ 2 * α * m := by field_simp
    _ ≤ _ := h1

#print axioms near_good
#print axioms far_lower
#print axioms family_lower
#print axioms ratio
end
end FCP.ShellPenalty
