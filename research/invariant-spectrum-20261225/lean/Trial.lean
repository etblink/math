import PointEstimate
import Exponent
import Cutoff

/-! LOCAL CANDIDATE, not qualified. S8 and S9 joined, for any field with the package of `FieldBound` and any vector with the two properties near rank one.

`Φ = c(r) e^{-G} Z`. `trial_ratio`: for every `κ ≥ 0` and `δ > 0` there is `L` with `∫ ‖(H - κ)Φ‖² ≤ δ ∫ ‖Φ‖²` and `0 < ∫ ‖Φ‖²`. -/
set_option autoImplicit false

namespace FCP.Trial
noncomputable section
open LineCalc PotentialCalc PhaseCalc FilterCalc FieldBound PairLevels PointEstimate Exponent ShellMass Finset Polynomial MeasureTheory
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The filtered vector at `x/‖x‖`. -/
def Zv (f : B → E →L[ℝ] E) (s : E) (x : B) : E := aeval (FilterCalc.T f x) (Levels.filter μ 16) s

/-- **The trial function.** -/
def Φ (f : B → E →L[ℝ] E) (s : E) (k L : ℝ) : B → E := F (Cutoff.c k L) (Zv f s)

/-- The Schrödinger operator on functions. -/
def H (f : B → E →L[ℝ] E) (φ : B → E) (x : B) : E := -(1 / 2 : ℝ) • ∑ p, fderiv ℝ (fun y => fderiv ℝ φ y (e p)) x (e p) + V x • φ x + f x (φ x)

/-! ### Support and smoothness. -/

theorem Φ_low (f : B → E →L[ℝ] E) (s : E) (k : ℝ) {L : ℝ} (hL : 0 < L) {x : B} (h : ‖x‖ ≤ L / 2) : Φ f s k L x = 0 := by
  have : Cutoff.c k L ‖x‖ = 0 := norm_eq_zero.mp ((Cutoff.c_norm k L _).trans (Cutoff.χ_low (by rw [div_le_iff₀ hL]; linarith)))
  unfold Φ F u; rw [this, smul_zero, zero_smul]

theorem Φ_high (f : B → E →L[ℝ] E) (s : E) (k : ℝ) {L : ℝ} (hL : 0 < L) {x : B} (h : 4 * L ≤ ‖x‖) : Φ f s k L x = 0 := by
  have : Cutoff.c k L ‖x‖ = 0 := norm_eq_zero.mp ((Cutoff.c_norm k L _).trans (Cutoff.χ_high (by rwa [le_div_iff₀ hL])))
  unfold Φ F u; rw [this, smul_zero, zero_smul]

theorem Φ_support (f : B → E →L[ℝ] E) (s : E) (k : ℝ) {L : ℝ} (hL : 0 < L) : HasCompactSupport (Φ f s k L) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : B) (4 * L)) fun x hx => by
    rw [mem_closedBall_zero_iff]; by_contra h; exact hx (Φ_high f s k hL (not_le.mp h).le)

theorem c_smooth (k L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Cutoff.c k L) := by
  unfold Cutoff.c
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun r : ℝ => ((k * r : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun r : ℝ => ((Cutoff.χ (r / L) : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (Cutoff.χ_smooth.comp (contDiff_id.div_const L))
  exact (contDiff_const.mul h1).cexp.mul h2

theorem poly_smooth {f : B → E →L[ℝ] E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (q : ℝ[X]) (s : E) {x : B} (hx : x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => aeval (FilterCalc.T f x) q s) x := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (FilterCalc.T f) x := (contDiffAt_const.div (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.mpr hx)).smul hf.contDiffAt
  simp only [aeval_eq_sum_range]
  exact (ContDiffAt.sum fun i _ => (h1.pow i).const_smul (q.coeff i)).clm_apply contDiffAt_const

theorem Φ_smooth {f : B → E →L[ℝ] E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (s : E) (k : ℝ) {L : ℝ} (hL : 0 < L) : ContDiff ℝ (⊤ : ℕ∞) (Φ f s k L) := contDiff_iff_contDiffAt.mpr fun x => by
  by_cases hx : x = 0
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    rw [hx]
    filter_upwards [Metric.ball_mem_nhds (0 : B) (by positivity : 0 < L / 2)] with y hy
    exact Φ_low f s k hL (mem_ball_zero_iff.mp hy).le
  · have hn := contDiffAt_norm ℝ hx (n := (⊤ : ℕ∞))
    have hV : ContDiff ℝ (⊤ : ℕ∞) (V : B → ℝ) := by unfold V M; fun_prop
    have hG : ContDiffAt ℝ (⊤ : ℕ∞) (G : B → ℝ) x := contDiffAt_const.mul (hV.contDiffAt.div hn (norm_ne_zero_iff.mpr hx))
    exact (hG.neg.exp.smul ((c_smooth k L).contDiffAt.comp x hn)).smul (poly_smooth hf _ s hx)

/-! ### The estimate for the trial function. -/

/-- The properties of the vector `s` used in the argument. -/
structure Data (K : Fin 3 → Fin 9 → E →L[ℂ] E) (f : B → E →L[ℝ] E) (s : E) (z b q : ℝ) : Prop where
  hK : ∀ a i v, ‖K a i v‖ ≤ 16 * ‖v‖
  hf : ∀ x v, f x v = μ • ∑ a, ∑ i, x (i, a) • K a i v
  hs : s ≠ 0
  hz : 0 < z
  hb : 0 ≤ b
  hq : 0 ≤ q
  low : ∀ x ≠ 0, z - b * (Real.sqrt (V x) / ‖x‖ ^ 2) ≤ ‖Zv f s x‖
  defect : ∀ x ≠ 0, ‖aeval (FilterCalc.T f x) ((X - C (-((16 : ℕ) * μ))) * Levels.filter μ 16) s‖ ≤ q * (Real.sqrt (V x) / ‖x‖ ^ 2)

variable {K : Fin 3 → Fin 9 → E →L[ℂ] E} {f : B → E →L[ℝ] E} {s : E} {z b q : ℝ}

theorem Data.smooth (h : Data K f s z b q) : ContDiff ℝ (⊤ : ℕ∞) f := by
  have h1 := (field_package h.hK h.hf).1
  rw [funext h1]
  exact ContDiff.sum fun p _ => (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun x : B => x p).smul contDiff_const

/-- The constant of the estimate. -/
def Q (a₁ a₂ k S q : ℝ) : ℝ := 1 / 2 * (2 * |k| * a₁ + a₂) * S + 2 * (S * (448 * (|k| + a₁) + 13988) + 2 * q)

theorem H_bound (h : Data K f s z b q) {a₁ a₂ : ℝ} (ha : ∀ t, |deriv Cutoff.χ t| ≤ a₁ ∧ |deriv (deriv Cutoff.χ) t| ≤ a₂) (k : ℝ) {L : ℝ} (hL : 2 ≤ L) {x : B} (hx : L / 2 ≤ ‖x‖) :
    ‖H f (Φ f s k L) x - (k ^ 2 / 2) • Φ f s k L x‖ ≤ Real.exp (-G x) * (1 + G x) ^ 2 * (Q a₁ a₂ k (size ‖s‖) q / Real.sqrt L) := by
  have hnt : Nontrivial E := ⟨s, 0, h.hs⟩
  have hL0 : 0 < L := by linarith
  have h1 : 1 ≤ ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have ha1 : 0 ≤ a₁ := (abs_nonneg _).trans (ha 0).1
  have ha2 : 0 ≤ a₂ := (abs_nonneg _).trans (ha 0).2
  obtain ⟨F₁, F₂, d, est⟩ := estimate (c := Cutoff.c k L) (c' := Cutoff.c' k L) (c'' := Cutoff.c'' k L) (c₁ := |k| + a₁) (c₂ := (2 * |k| * a₁ + a₂) / L) (κ := k ^ 2 / 2) h.hK h.hf s h.defect h.hq (fun r _ => Cutoff.c_deriv k L r) (fun r _ => Cutoff.c'_deriv k L r)
  have e1 := est x h1 (Cutoff.c_le k L _) (Cutoff.c'_le ha k (by linarith) _) (Cutoff.c''_le ha k (by linarith) _)
  have e2 : ∑ p, fderiv ℝ (fun y => fderiv ℝ (Φ f s k L) y (e p)) x (e p) = ∑ p, F₂ p x := sum_congr rfl fun p _ => (fderiv_eq d (contDiff_infty.mp (Φ_smooth h.smooth s k hL0) 2) hx0 p).2
  have hS : 0 ≤ size ‖s‖ := mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (norm_nonneg _)
  unfold H
  rw [e2]
  refine e1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsL := Real.sqrt_pos.mpr hL0
  have hsx := Real.sqrt_pos.mpr (by linarith : 0 < ‖x‖)
  have hs2 := Real.mul_self_sqrt hL0.le
  have hsx2 := Real.mul_self_sqrt (by linarith : 0 ≤ ‖x‖)
  have c1 : 1 / L ≤ 1 / Real.sqrt L := one_div_le_one_div_of_le hsL (by nlinarith [Real.one_le_sqrt.mpr (by linarith : 1 ≤ L)])
  have c2 : 1 / Real.sqrt ‖x‖ ≤ 2 / Real.sqrt L := by
    rw [div_le_div_iff₀ hsx hsL, one_mul]
    exact (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2
  have hW : 0 ≤ size ‖s‖ * (448 * (|k| + a₁) + 13988) + 2 * q := by have := h.hq; positivity
  calc 1 / 2 * ((2 * |k| * a₁ + a₂) / L) * size ‖s‖ + (size ‖s‖ * (448 * (|k| + a₁) + 13988) + 2 * q) / Real.sqrt ‖x‖
      = 1 / 2 * (2 * |k| * a₁ + a₂) * size ‖s‖ * (1 / L) + (size ‖s‖ * (448 * (|k| + a₁) + 13988) + 2 * q) * (1 / Real.sqrt ‖x‖) := by ring
    _ ≤ 1 / 2 * (2 * |k| * a₁ + a₂) * size ‖s‖ * (1 / Real.sqrt L) + (size ‖s‖ * (448 * (|k| + a₁) + 13988) + 2 * q) * (2 / Real.sqrt L) :=
        add_le_add (mul_le_mul_of_nonneg_left c1 (by positivity)) (mul_le_mul_of_nonneg_left c2 hW)
    _ = _ := by unfold Q; ring

/-- Outside the support everything vanishes. -/
theorem H_zero (f : B → E →L[ℝ] E) (s : E) (k : ℝ) {L : ℝ} (hL : 0 < L) {x : B} (hx : ‖x‖ < L / 2 ∨ 4 * L < ‖x‖) : H f (Φ f s k L) x = 0 ∧ Φ f s k L x = 0 := by
  have h0 : ∀ᶠ y in nhds x, Φ f s k L y = 0 := by
    rcases hx with hx | hx
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy using Φ_low f s k hL (le_of_lt hy)
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy using Φ_high f s k hL (le_of_lt hy)
  have h1 : ∀ p, fderiv ℝ (fun y => fderiv ℝ (Φ f s k L) y (e p)) x (e p) = 0 := fun p => by
    have h2 : (fun y => fderiv ℝ (Φ f s k L) y (e p)) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [h0.eventually_nhds] with y hy
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : E)) hy]; simp
    rw [h2.fderiv_eq]; simp
  refine ⟨?_, h0.self_of_nhds⟩
  unfold H
  simp only [h1, h0.self_of_nhds, sum_const_zero, smul_zero, map_zero, add_zero]


/-! ### Norms. -/

theorem H_continuous (h : Data K f s z b q) (k : ℝ) {L : ℝ} (hL : 0 < L) : Continuous (H f (Φ f s k L)) := by
  have h1 := Φ_smooth h.smooth s k hL
  have h2 : ∀ p : Fin 9 × Fin 3, ContDiff ℝ (⊤ : ℕ∞) fun y => fderiv ℝ (Φ f s k L) y (e p) := fun p => (h1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have h3 : ∀ p : Fin 9 × Fin 3, Continuous fun x => fderiv ℝ (fun y => fderiv ℝ (Φ f s k L) y (e p)) x (e p) := fun p => (((h2 p).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).continuous
  unfold H
  exact (((continuous_finsetSum _ fun p _ => h3 p).const_smul _).add (V_continuous.smul h1.continuous)).add (h.smooth.continuous.clm_apply h1.continuous)

omit [NormedSpace ℂ E] in
theorem sq_integrable {φ : B → E} (hc : Continuous φ) {R : ℝ} (h0 : ∀ x, R < ‖x‖ → φ x = 0) : Integrable fun x => ‖φ x‖ ^ 2 := by
  refine (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : B) R) fun x hx => ?_)
  rw [mem_closedBall_zero_iff]; by_contra h
  exact hx (by change ‖φ x‖ ^ 2 = 0; rw [h0 x (not_le.mp h)]; simp)

/-- **Ratio of the norms.** -/
theorem trial_ratio (h : Data K f s z b q) (k : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ L : ℝ, 0 < L ∧ 0 < ∫ x, ‖Φ f s k L x‖ ^ 2 ∧ ∫ x, ‖H f (Φ f s k L) x - (k ^ 2 / 2) • Φ f s k L x‖ ^ 2 ≤ δ * ∫ x, ‖Φ f s k L x‖ ^ 2 := by
  obtain ⟨a₁, a₂, -, -, ha⟩ := Cutoff.χ_bounds
  set q₀ := Q a₁ a₂ k (size ‖s‖) q with hq₀
  have hz := h.hz
  have hN : 0 < N₀ := by unfold N₀; positivity
  have hR : 0 < R₀ := by unfold R₀; positivity
  -- how large `2^J` must be
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (8 * b ^ 2 * N₀ * R₀ / z ^ 2 + 4 * q₀ ^ 2 * N₀ * (R₀ + 1) / (z ^ 2 * δ) + 2) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨j, hj, hg⟩ := good_shell J
  let L : ℝ := 2 ^ (j + 3)
  have hLJ : (2 : ℝ) ^ J ≤ L := pow_le_pow_right₀ (by norm_num) (by omega)
  have p1 : 0 ≤ 8 * b ^ 2 * N₀ * R₀ / z ^ 2 := by positivity
  have p2 : 0 ≤ 4 * q₀ ^ 2 * N₀ * (R₀ + 1) / (z ^ 2 * δ) := by positivity
  have hL2 : 2 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLa : 8 * b ^ 2 * N₀ * R₀ ≤ L * z ^ 2 := by
    rw [← div_le_iff₀ (by positivity)]; linarith
  have hLb : 4 * q₀ ^ 2 * N₀ * (R₀ + 1) ≤ L * (z ^ 2 * δ) := by
    rw [← div_le_iff₀ (by positivity)]; linarith
  have e1 : L / 2 = 2 ^ (j + 2) := by change (2 : ℝ) ^ (j + 3) / 2 = _; rw [pow_succ]; ring
  have e2 : 4 * L = 2 ^ (j + 5) := by change 4 * (2 : ℝ) ^ (j + 3) = _; rw [pow_add 2 j 5, pow_add 2 j 3]; ring
  have hm := mass_pos (j + 2)
  have cΦ := (Φ_smooth h.smooth s k hL0).continuous
  have iΦ : Integrable fun x => ‖Φ f s k L x‖ ^ 2 := sq_integrable cΦ (R := 4 * L) fun x hx => Φ_high f s k hL0 hx.le
  have iΨ : Integrable fun x => ‖H f (Φ f s k L) x - (k ^ 2 / 2) • Φ f s k L x‖ ^ 2 :=
    sq_integrable ((H_continuous h k hL0).sub (cΦ.const_smul _)) (R := 4 * L) fun x hx => by
      obtain ⟨a, b⟩ := H_zero f s k hL0 (Or.inr hx); rw [a, b, smul_zero, sub_zero]
  -- lower bound of the norm
  have low := lower (Φ := Φ f s k L) (a := z ^ 2 / 2) (b := 2 * b ^ 2 / L) (by positivity) hg iΦ fun x hx => by
    have hx1 : L ≤ ‖x‖ := hx.1
    have hx2 : ‖x‖ < 2 * L := by have := hx.2; rw [pow_succ] at this; linarith
    have hr : 0 < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := norm_pos_iff.mp hr
    have hG := G_nonneg x
    have hc : ‖Cutoff.c k L ‖x‖‖ = 1 := by
      rw [Cutoff.c_norm]; exact Cutoff.χ_one (by rw [le_div_iff₀ hL0]; linarith) (by rw [div_le_iff₀ hL0]; linarith)
    have hn : ‖Φ f s k L x‖ ^ 2 = Real.exp (-(2 * G x)) * ‖Zv f s x‖ ^ 2 := by
      unfold Φ F u
      rw [norm_smul, norm_smul, hc, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hn]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hgap : (Real.sqrt (V x) / ‖x‖ ^ 2) ^ 2 ≤ 2 * G x / L := by
      rw [div_pow, Real.sq_sqrt (V_nonneg' x), V_G hx0, div_le_div_iff₀ (by positivity) hL0]
      have t1 : L ≤ ‖x‖ ^ 3 := by nlinarith [sq_nonneg ‖x‖, one_le_pow₀ (n := 2) (by linarith : (1 : ℝ) ≤ ‖x‖)]
      have t2 : 2 * μ ≤ 2 := by linarith [μ_le]
      calc 2 * μ * (G x * ‖x‖) * L ≤ 2 * (G x * ‖x‖) * ‖x‖ ^ 3 := by gcongr
        _ = _ := by ring
    have hZ := h.low x hx0
    have hy : 0 ≤ b * (Real.sqrt (V x) / ‖x‖ ^ 2) := mul_nonneg h.hb (by positivity)
    have t3 : z ^ 2 / 2 - (b * (Real.sqrt (V x) / ‖x‖ ^ 2)) ^ 2 ≤ ‖Zv f s x‖ ^ 2 := by
      set y := b * (Real.sqrt (V x) / ‖x‖ ^ 2)
      by_cases hzy : y ≤ z
      · have : (z - y) ^ 2 ≤ ‖Zv f s x‖ ^ 2 := pow_le_pow_left₀ (by linarith) hZ 2
        nlinarith [sq_nonneg (z - 2 * y)]
      · nlinarith [sq_nonneg ‖Zv f s x‖, not_le.mp hzy]
    refine le_trans ?_ t3
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hgap (sq_nonneg b)
    have e : 2 * b ^ 2 / L * G x = b ^ 2 * (2 * G x / L) := by ring
    linarith
  -- upper bound of the defect
  have up := upper (Ψ := fun x => H f (Φ f s k L) x - (k ^ 2 / 2) • Φ f s k L x) (D := q₀ ^ 2 / L) (by positivity) hg iΨ (fun x hx => by
      constructor
      · by_contra hc
        obtain ⟨a, b⟩ := H_zero f s k hL0 (Or.inl (by rw [e1]; exact not_le.mp hc)); exact hx (by simp only [a, b, smul_zero, sub_zero])
      · by_contra hc
        rcases eq_or_lt_of_le (not_lt.mp hc) with hc | hc
        · -- on the sphere itself, by continuity
          refine hx ?_
          have hcont : Continuous fun x => H f (Φ f s k L) x - (k ^ 2 / 2) • Φ f s k L x := (H_continuous h k hL0).sub (cΦ.const_smul _)
          have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [← hc]; positivity)
          have hl : Filter.Tendsto (fun t : ℝ => (1 + t) • x) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
            have : Continuous fun t : ℝ => (1 + t) • x := by fun_prop
            simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
          refine tendsto_nhds_unique ((hcont.tendsto x).comp hl) (tendsto_const_nhds.congr' ?_)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : 0 < t := ht
          have : 4 * L < ‖(1 + t) • x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), e2, hc]; nlinarith [norm_pos_iff.mpr hx0]
          obtain ⟨a, b⟩ := H_zero f s k hL0 (Or.inr this)
          simp only [Function.comp, a, b, smul_zero, sub_zero]
        · obtain ⟨a, b⟩ := H_zero f s k hL0 (Or.inr (by rw [e2]; exact hc)); exact hx (by simp only [a, b, smul_zero, sub_zero])) fun x hx => by
    have h1 := H_bound h ha k hL2 (x := x) (by rw [e1]; exact hx)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans (le_of_eq ?_)
    have e3 : Real.exp (-(2 * G x)) = Real.exp (-G x) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e3, ← hq₀, mul_pow, mul_pow, div_pow, Real.sq_sqrt hL0.le]; ring
  -- comparison
  have hlow : z ^ 2 / 4 * mass (G : B → ℝ) (j + 3) ≤ ∫ x, ‖Φ f s k L x‖ ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hm.le) low
    have : 2 * b ^ 2 / L * N₀ * R₀ ≤ z ^ 2 / 4 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hL0]; linarith
    linarith
  refine ⟨L, hL0, lt_of_lt_of_le (by positivity) hlow, up.trans ?_⟩
  have h5 : q₀ ^ 2 / L * N₀ * (R₀ + 1) ≤ δ * (z ^ 2 / 4) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hL0]; linarith
  calc q₀ ^ 2 / L * N₀ * (R₀ + 1) * mass (G : B → ℝ) (j + 3) ≤ δ * (z ^ 2 / 4) * mass (G : B → ℝ) (j + 3) := mul_le_mul_of_nonneg_right h5 hm.le
    _ = δ * (z ^ 2 / 4 * mass (G : B → ℝ) (j + 3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hδ.le

/-- The data from the package of the field and the two facts at rank-one points. -/
theorem data_of (hK : ∀ a i v, ‖K a i v‖ ≤ 16 * ‖v‖) (hf : ∀ x v, f x v = μ • ∑ a, ∑ i, x (i, a) • K a i v) (hs : s ≠ 0) (hz : 0 < z) {e : ℝ} (he : e = -((16 : ℕ) * μ))
    (hr : ∀ (n : Fin 9 → ℝ) (q : Fin 3 → ℝ), ∑ i, n i ^ 2 = 1 → ∑ b, q b ^ 2 = 1 → ‖aeval (f (FrameField.valley 1 n q)) (Levels.filter μ 16) s‖ = z ∧ aeval (f (FrameField.valley 1 n q)) ((X - C e) * Levels.filter μ 16) s = 0) :
    Data K f s z (Levels.normal μ 16 * (16 * 72 ^ 15 * 360) * ‖s‖) (Levels.normal μ 16 * (17 * 72 ^ 16 * 360) * ‖s‖) := by
  have hn : 0 ≤ Levels.normal μ 16 := abs_nonneg _
  have hT : ∀ x, FilterCalc.T f x = f (‖x‖⁻¹ • x) := fun x => by
    unfold FilterCalc.T; rw [(field_package hK hf).2.2.2.2, one_div]
  refine ⟨hK, hf, hs, hz, by positivity, by positivity, fun x hx => ?_, fun x hx => ?_⟩
  · have h := (near_package hK hf hs he hr x hx).1
    unfold gap at h; rw [V_eq] at h
    unfold Zv; rw [hT]; exact h
  · have h := (near_package hK hf hs he hr x hx).2
    unfold gap at h; rw [V_eq, he] at h
    rw [hT]; exact h

theorem Data.of_pack {e : ℝ} (h : Pack K f s z e) : Data K f s z (Levels.normal μ 16 * (16 * 72 ^ 15 * 360) * ‖s‖) (Levels.normal μ 16 * (17 * 72 ^ 16 * 360) * ‖s‖) := data_of h.hK h.hf h.hs h.hz h.he h.hr

theorem Data.unit (h : Data K f s z b q) (x : B) : Zv f s x = aeval (f (‖x‖⁻¹ • x)) (Levels.filter μ 16) s := by
  unfold Zv FilterCalc.T; rw [(field_package h.hK h.hf).2.2.2.2, one_div]

/-- Transport of the trial function by a linear isometry of `x` that preserves `V`. -/
theorem Data.transport (h : Data K f s z b q) (k L : ℝ) {R : B → B} (hR : ∀ x, ‖R x‖ = ‖x‖) (hR' : ∀ (t : ℝ) x, R (t • x) = t • R x) (hV : ∀ x, V (R x) = V x) {U : E → E} (hU : ∀ (c : ℂ) v, U (c • v) = c • U v)
    (hZ : ∀ y, U (aeval (f y) (Levels.filter μ 16) s) = aeval (f (R y)) (Levels.filter μ 16) s) (x : B) : U (Φ f s k L x) = Φ f s k L (R x) := by
  unfold Φ F
  rw [hU, h.unit, h.unit, hZ, hR', hR]
  unfold u PhaseCalc.G
  rw [hV, hR]

#print axioms Φ_smooth
#print axioms H_bound
#print axioms H_zero
#print axioms trial_ratio
#print axioms data_of
#print axioms Data.of_pack
end
end FCP.Trial
