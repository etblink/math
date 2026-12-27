import Mathlib

/-! LOCAL CANDIDATE, not qualified. Mathlib only. Obligation D1 of `PROOF_OBLIGATION_ODD`, the oscillators.

A Poincaré inequality for the weight `exp (-ω |x|²)` on a finite-dimensional space, for functions with values in a Hilbert space. The constant is not sharp. Method: turn the pair `(x, y)` into `(x cos θ + y sin θ, -x sin θ + y cos θ)` and integrate over `θ`; the turn preserves volume and the weight. No Hermite functions, no spectral theory. -/
set_option autoImplicit false

namespace FCP.GaussianGap
noncomputable section
open MeasureTheory Real
open scoped ENNReal
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The turn. -/

/-- `(x, y) ↦ (x cos θ + y sin θ, -x sin θ + y cos θ)`. -/
def turn (θ : ℝ) (p : E × E) : E × E := (cos θ • p.1 + sin θ • p.2, -sin θ • p.1 + cos θ • p.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem turn_norm (θ : ℝ) (p : E × E) : ‖(turn θ p).1‖ ^ 2 + ‖(turn θ p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  unfold turn
  simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, norm_neg, Real.norm_eq_abs, sq_abs]
  linear_combination (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * sin_sq_add_cos_sq θ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem turn_turn (θ : ℝ) (p : E × E) : turn (-θ) (turn θ p) = p := by
  have h := sin_sq_add_cos_sq θ
  unfold turn
  rw [cos_neg, sin_neg]
  refine Prod.ext ?_ ?_
  · change cos θ • (cos θ • p.1 + sin θ • p.2) + -sin θ • (-sin θ • p.1 + cos θ • p.2) = p.1
    have : cos θ • (cos θ • p.1 + sin θ • p.2) + -sin θ • (-sin θ • p.1 + cos θ • p.2) = (sin θ ^ 2 + cos θ ^ 2) • p.1 := by module
    rw [this, h, one_smul]
  · change - -sin θ • (cos θ • p.1 + sin θ • p.2) + cos θ • (-sin θ • p.1 + cos θ • p.2) = p.2
    have : - -sin θ • (cos θ • p.1 + sin θ • p.2) + cos θ • (-sin θ • p.1 + cos θ • p.2) = (sin θ ^ 2 + cos θ ^ 2) • p.2 := by module
    rw [this, h, one_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem turn_add (θ : ℝ) (p q : E × E) : turn θ (p + q) = turn θ p + turn θ q := by
  refine Prod.ext ?_ ?_ <;> simp only [turn, Prod.fst_add, Prod.snd_add] <;> module

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem turn_smul (θ c : ℝ) (p : E × E) : turn θ (c • p) = c • turn θ p := by
  refine Prod.ext ?_ ?_ <;> simp only [turn, Prod.smul_fst, Prod.smul_snd] <;> module

/-- The turn as an isometry of the Hilbert sum. -/
def turnIso (θ : ℝ) : WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) where
  toFun p := WithLp.toLp 2 (turn θ (WithLp.ofLp p))
  invFun p := WithLp.toLp 2 (turn (-θ) (WithLp.ofLp p))
  left_inv p := by change WithLp.toLp 2 (turn (-θ) (turn θ (WithLp.ofLp p))) = p; rw [turn_turn]
  right_inv p := by
    change WithLp.toLp 2 (turn θ (turn (-θ) (WithLp.ofLp p))) = p
    have := turn_turn (-θ) (WithLp.ofLp p)
    rw [neg_neg] at this; rw [this]
  map_add' p q := congrArg (WithLp.toLp 2) (turn_add θ (WithLp.ofLp p) (WithLp.ofLp q))
  map_smul' c p := congrArg (WithLp.toLp 2) (turn_smul θ c (WithLp.ofLp p))
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    exact turn_norm θ _

theorem turn_preserving (θ : ℝ) : MeasurePreserving (turn θ : E × E → E × E) := by
  have h := ((WithLp.volume_preserving_ofLp E E).comp (turnIso (E := E) θ).measurePreserving).comp (WithLp.volume_preserving_toLp E E)
  exact h

/-! ### The weight. -/

/-- `exp (-ω |x|²)`. -/
def ρ (ω : ℝ) (x : E) : ℝ := exp (-ω * ‖x‖ ^ 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ρ_pos [NormedSpace ℝ E] (ω : ℝ) (x : E) : 0 < ρ ω x := exp_pos _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ρ_continuous (ω : ℝ) : Continuous (ρ ω : E → ℝ) := by unfold ρ; fun_prop

/-- `∫ exp (-ω |x|²)`. -/
def Z (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ω : ℝ) : ℝ := ∫ x : E, ρ ω x

theorem ρ_integrable {ω : ℝ} (hω : 0 < ω) : Integrable (ρ ω : E → ℝ) := by
  by_contra h
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hω
  have h2 : ∫ v : E, rexp (-ω * ‖v‖ ^ 2) = 0 := integral_undef h
  rw [h2] at h1
  exact absurd h1.symm (rpow_pos_of_pos (by positivity) _).ne'

theorem Z_pos {ω : ℝ} (hω : 0 < ω) : 0 < Z E ω := by
  unfold Z ρ; rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hω]; exact rpow_pos_of_pos (by positivity) _

theorem Z_half {ω : ℝ} (hω : 0 < ω) : Z E (ω / 2) = 2 ^ (Module.finrank ℝ E / 2 : ℝ) * Z E ω := by
  unfold Z ρ
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hω, GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hω), ← mul_rpow zero_le_two (by positivity)]
  congr 1; field_simp

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `|x|² exp (-ω |x|²) ≤ exp (-ω |x|² / 2) / ω`. -/
theorem moment_le [NormedSpace ℝ E] {ω : ℝ} (hω : 0 < ω) (x : E) : ‖x‖ ^ 2 * ρ ω x ≤ ρ (ω / 2) x / ω := by
  rw [le_div_iff₀ hω]
  set t := ω * ‖x‖ ^ 2 with ht
  have e1 : ρ ω x = exp (-(t / 2)) * exp (-(t / 2)) := by unfold ρ; rw [← exp_add]; congr 1; rw [ht]; ring
  have e2 : ρ (ω / 2) x = exp (-(t / 2)) := by unfold ρ; congr 1; rw [ht]; ring
  have h1 : t / 2 + 1 ≤ exp (t / 2) := add_one_le_exp _
  have h2 : (t / 2) * 2 ≤ exp (t / 2) := by
    have := add_one_le_exp (t / 2 - 1)
    have h3 : exp (t / 2 - 1) * exp 1 = exp (t / 2) := by rw [← exp_add]; congr 1; ring
    have h4 : (2 : ℝ) ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
    by_cases h5 : 0 ≤ t / 2
    · rw [← h3]; nlinarith
    · have := exp_pos (t / 2); linarith
  have h3 : t * exp (-(t / 2)) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; linarith
  rw [e1, e2]
  calc ‖x‖ ^ 2 * (exp (-(t / 2)) * exp (-(t / 2))) * ω = t * exp (-(t / 2)) * exp (-(t / 2)) := by rw [ht]; ring
    _ ≤ 1 * exp (-(t / 2)) := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    _ = _ := one_mul _

theorem moment_integral {ω : ℝ} (hω : 0 < ω) : ∫⁻ x : E, ENNReal.ofReal (‖x‖ ^ 2 * ρ ω x) ≤ ENNReal.ofReal (2 ^ (Module.finrank ℝ E / 2 : ℝ) * Z E ω / ω) := by
  calc _ ≤ ∫⁻ x : E, ENNReal.ofReal (ρ (ω / 2) x / ω) := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (moment_le hω x)
    _ = ENNReal.ofReal (∫ x : E, ρ (ω / 2) x / ω) := (ofReal_integral_eq_lintegral_ofReal ((ρ_integrable (half_pos hω)).div_const ω) (Filter.Eventually.of_forall fun x => (div_pos (ρ_pos _ x) hω).le)).symm
    _ = _ := by rw [integral_div]; congr 2; exact Z_half hω

/-! ### The pair. -/

/-- `(∫ u)² ≤ L ∫ u²`. -/
theorem sq_integral_le {u : ℝ → ℝ} (hu : Continuous u) {L : ℝ} (hL : 0 < L) : (∫ t in (0 : ℝ)..L, u t) ^ 2 ≤ L * ∫ t in (0 : ℝ)..L, u t ^ 2 := by
  set I := ∫ t in (0 : ℝ)..L, u t with hI
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..L, (u t - I / L) ^ 2 := intervalIntegral.integral_nonneg hL.le fun t _ => sq_nonneg _
  have h2 : ∫ t in (0 : ℝ)..L, (u t - I / L) ^ 2 = (∫ t in (0 : ℝ)..L, u t ^ 2) - 2 * (I / L) * I + L * (I / L) ^ 2 := by
    have e : (fun t => (u t - I / L) ^ 2) = fun t => u t ^ 2 - 2 * (I / L) * u t + (I / L) ^ 2 := by funext t; ring
    rw [e, intervalIntegral.integral_add ((by fun_prop : Continuous fun t => u t ^ 2 - 2 * (I / L) * u t).intervalIntegrable _ _) (intervalIntegrable_const),
      intervalIntegral.integral_sub ((by fun_prop : Continuous fun t => u t ^ 2).intervalIntegrable _ _) ((by fun_prop : Continuous fun t => 2 * (I / L) * u t).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hI, sub_zero, smul_eq_mul]
  rw [h2] at h1
  have h3 : (∫ t in (0 : ℝ)..L, u t ^ 2) - 2 * (I / L) * I + L * (I / L) ^ 2 = (∫ t in (0 : ℝ)..L, u t ^ 2) - I ^ 2 / L := by field_simp; ring
  rw [h3, sub_nonneg, div_le_iff₀ hL] at h1
  linarith

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem turn_continuous : Continuous fun q : (E × E) × ℝ => turn q.2 q.1 := by unfold turn; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Along the quarter circle from `x` to `y`. -/
theorem difference {w : E → F} (hw : ContDiff ℝ 1 w) (p : E × E) :
    ‖w p.2 - w p.1‖ ^ 2 ≤ π / 2 * ∫ θ in (0 : ℝ)..π / 2, ‖fderiv ℝ w (turn θ p).1 (turn θ p).2‖ ^ 2 := by
  have hD : ∀ θ, HasDerivAt (fun θ => w (turn θ p).1) (fderiv ℝ w (turn θ p).1 (turn θ p).2) θ := fun θ => by
    have h1 : HasDerivAt (fun θ => cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2) θ := ((hasDerivAt_cos θ).smul_const p.1).add ((hasDerivAt_sin θ).smul_const p.2)
    exact ((hw.differentiable one_ne_zero (turn θ p).1).hasFDerivAt).comp_hasDerivAt θ h1
  have ht : Continuous fun θ => turn θ p := turn_continuous.comp (Continuous.prodMk continuous_const continuous_id)
  have hc : Continuous fun θ => fderiv ℝ w (turn θ p).1 (turn θ p).2 := ((hw.continuous_fderiv one_ne_zero).comp (continuous_fst.comp ht)).clm_apply (continuous_snd.comp ht)
  have h1 : ∫ θ in (0 : ℝ)..π / 2, fderiv ℝ w (turn θ p).1 (turn θ p).2 = w p.2 - w p.1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hD θ) (hc.intervalIntegrable _ _)]
    simp [turn]
  rw [← h1]
  have h2 := intervalIntegral.norm_integral_le_integral_norm (f := fun θ => fderiv ℝ w (turn θ p).1 (turn θ p).2) (μ := volume) (by positivity : (0 : ℝ) ≤ π / 2)
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (sq_integral_le hc.norm (by positivity))

/-- **The pair bound.** -/
theorem pair_bound {w : E → F} (hw : ContDiff ℝ 1 w) {ω : ℝ} (hω : 0 < ω) :
    ∫⁻ p : E × E, ENNReal.ofReal (ρ ω p.1 * ρ ω p.2 * ‖w p.2 - w p.1‖ ^ 2) ≤
      ENNReal.ofReal ((π / 2) ^ 2 * (2 ^ (Module.finrank ℝ E / 2 : ℝ) * Z E ω / ω)) * ∫⁻ u : E, ENNReal.ofReal (ρ ω u * ‖fderiv ℝ w u‖ ^ 2) := by
  let h : E × E → ℝ := fun q => ρ ω q.1 * ρ ω q.2 * ‖fderiv ℝ w q.1 q.2‖ ^ 2
  have hDc := hw.continuous_fderiv one_ne_zero
  have hρ := ρ_continuous (E := E) ω
  have hh : Continuous h := ((hρ.comp continuous_fst).mul (hρ.comp continuous_snd)).mul (((hDc.comp continuous_fst).clm_apply continuous_snd).norm.pow 2)
  have h0 : ∀ q, 0 ≤ h q := fun q => mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (sq_nonneg _)
  have inv : ∀ θ (p : E × E), ρ ω p.1 * ρ ω p.2 = ρ ω (turn θ p).1 * ρ ω (turn θ p).2 := fun θ p => by
    unfold ρ; rw [← exp_add, ← exp_add]; congr 1; linear_combination ω * turn_norm θ p
  have hint : ∀ p : E × E, Continuous fun θ => h (turn θ p) := fun p => hh.comp (turn_continuous.comp (Continuous.prodMk continuous_const continuous_id))
  have step1 : ∀ p : E × E, ENNReal.ofReal (ρ ω p.1 * ρ ω p.2 * ‖w p.2 - w p.1‖ ^ 2) ≤ ENNReal.ofReal (π / 2) * ∫⁻ θ in Set.Ioc 0 (π / 2), ENNReal.ofReal (h (turn θ p)) := fun p => by
    have e1 : ρ ω p.1 * ρ ω p.2 * ‖w p.2 - w p.1‖ ^ 2 ≤ π / 2 * ∫ θ in (0 : ℝ)..π / 2, h (turn θ p) := by
      have e2 : ∫ θ in (0 : ℝ)..π / 2, h (turn θ p) = ρ ω p.1 * ρ ω p.2 * ∫ θ in (0 : ℝ)..π / 2, ‖fderiv ℝ w (turn θ p).1 (turn θ p).2‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ => by change ρ ω (turn θ p).1 * ρ ω (turn θ p).2 * _ = _; rw [← inv]
      rw [e2, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (difference hw p) (mul_nonneg (ρ_pos ω p.1).le (ρ_pos ω p.2).le)
    refine (ENNReal.ofReal_le_ofReal e1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le (by positivity)]
    congr 1
    exact ofReal_integral_eq_lintegral_ofReal ((hint p).integrableOn_Ioc) (Filter.Eventually.of_forall fun θ => h0 _)
  have hm : Measurable fun q : E × E => ENNReal.ofReal (h q) := (ENNReal.continuous_ofReal.comp hh).measurable
  have step2 : ∫⁻ q : E × E, ENNReal.ofReal (h q) ≤ (∫⁻ u : E, ENNReal.ofReal (ρ ω u * ‖fderiv ℝ w u‖ ^ 2)) * ENNReal.ofReal (2 ^ (Module.finrank ℝ E / 2 : ℝ) * Z E ω / ω) := by
    calc _ ≤ ∫⁻ q : E × E, ENNReal.ofReal (ρ ω q.1 * ‖fderiv ℝ w q.1‖ ^ 2) * ENNReal.ofReal (‖q.2‖ ^ 2 * ρ ω q.2) := lintegral_mono fun q => by
          rw [← ENNReal.ofReal_mul (mul_nonneg (ρ_pos ω q.1).le (sq_nonneg _))]
          refine ENNReal.ofReal_le_ofReal ?_
          have e3 : ‖fderiv ℝ w q.1 q.2‖ ^ 2 ≤ ‖fderiv ℝ w q.1‖ ^ 2 * ‖q.2‖ ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
          calc h q ≤ ρ ω q.1 * ρ ω q.2 * (‖fderiv ℝ w q.1‖ ^ 2 * ‖q.2‖ ^ 2) := mul_le_mul_of_nonneg_left e3 (mul_nonneg (ρ_pos ω q.1).le (ρ_pos ω q.2).le)
            _ = _ := by ring
      _ = (∫⁻ u : E, ENNReal.ofReal (ρ ω u * ‖fderiv ℝ w u‖ ^ 2)) * ∫⁻ v : E, ENNReal.ofReal (‖v‖ ^ 2 * ρ ω v) :=
          lintegral_prod_mul (ENNReal.continuous_ofReal.comp (hρ.mul (hDc.norm.pow 2))).measurable.aemeasurable (ENNReal.continuous_ofReal.comp ((continuous_norm.pow 2).mul hρ)).measurable.aemeasurable
      _ ≤ _ := mul_le_mul_right (moment_integral hω) _
  calc _ ≤ ∫⁻ p : E × E, ENNReal.ofReal (π / 2) * ∫⁻ θ in Set.Ioc 0 (π / 2), ENNReal.ofReal (h (turn θ p)) := lintegral_mono step1
    _ = ENNReal.ofReal (π / 2) * ∫⁻ p : E × E, ∫⁻ θ in Set.Ioc 0 (π / 2), ENNReal.ofReal (h (turn θ p)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (π / 2) * ∫⁻ θ in Set.Ioc 0 (π / 2), ∫⁻ p : E × E, ENNReal.ofReal (h (turn θ p)) := by
        rw [lintegral_lintegral_swap]
        exact (hm.comp turn_continuous.measurable).aemeasurable
    _ = ENNReal.ofReal (π / 2) * ∫⁻ θ in Set.Ioc 0 (π / 2), ∫⁻ q : E × E, ENNReal.ofReal (h q) := by
        congr 1; exact lintegral_congr fun θ => (turn_preserving θ).lintegral_comp hm
    _ = ENNReal.ofReal (π / 2) * (ENNReal.ofReal (π / 2) * ∫⁻ q : E × E, ENNReal.ofReal (h q)) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm (∫⁻ q : E × E, ENNReal.ofReal (h q))]
    _ ≤ ENNReal.ofReal (π / 2) * (ENNReal.ofReal (π / 2) * ((∫⁻ u : E, ENNReal.ofReal (ρ ω u * ‖fderiv ℝ w u‖ ^ 2)) * ENNReal.ofReal (2 ^ (Module.finrank ℝ E / 2 : ℝ) * Z E ω / ω))) := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), sq, ENNReal.ofReal_mul (by positivity)]; ring

/-! ### The gap. -/
section Gap
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `exp (-ω |x|² / 2)`, the lowest state. -/
def g (ω : ℝ) (x : E) : ℝ := exp (-(ω / 2) * ‖x‖ ^ 2)

/-- `∂f + ω x f`, the lowering operators in all directions at once. -/
def lower (ω : ℝ) (f : E → F) (x : E) : E →L[ℝ] F := fderiv ℝ f x + (ω • innerSL ℝ x).smulRight (f x)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem g_sq (ω : ℝ) (x : E) : g ω x * g ω x = ρ ω x := by unfold g ρ; rw [← exp_add]; congr 1; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
theorem inv_deriv (ω : ℝ) (x : E) : HasFDerivAt (fun x : E => exp (ω / 2 * ‖x‖ ^ 2)) (exp (ω / 2 * ‖x‖ ^ 2) • (ω • innerSL ℝ x)) x := by
  have h1 : HasFDerivAt (fun x : E => ω / 2 * ‖x‖ ^ 2) (ω • innerSL ℝ x) x := by
    have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (ω / 2)
    convert h2 using 1
    ext v; simp; ring
  exact h1.exp

omit [CompleteSpace F] in
theorem lower_integrable {f : E → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (ω : ℝ) : Integrable fun x => ‖lower ω f x‖ ^ 2 := by
  have lc : Continuous (lower ω f) := by
    have h1 : Continuous fun x : E => ω • innerSL ℝ x := (innerSL ℝ).continuous.const_smul ω
    exact (hf.continuous_fderiv one_ne_zero).add (((ContinuousLinearMap.smulRightL ℝ E F).continuous.comp h1).clm_apply hf.continuous)
  have ls : HasCompactSupport fun x => ‖lower ω f x‖ ^ 2 := by
    refine HasCompactSupport.intro (hs.union (hs.fderiv (𝕜 := ℝ))) fun x hx => ?_
    rw [Set.mem_union, not_or] at hx
    have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport hx.1
    have h2 : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport hx.2
    simp [lower, h1, h2]
  exact (lc.norm.pow 2).integrable_of_hasCompactSupport ls

set_option maxHeartbeats 1600000 in
/-- **Gap of the oscillator.** `f` once continuously differentiable with compact support, values in a Hilbert space:
`∫ |f|² - |∫ g f|² / Z ≤ (π²/8) (2^{n/2}/ω) ∫ |∂f + ω x f|²`. -/
theorem gap {f : E → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {ω : ℝ} (hω : 0 < ω) :
    (∫ x, ‖f x‖ ^ 2) - ‖∫ x, g ω x • f x‖ ^ 2 / Z E ω ≤ π ^ 2 / 8 * (2 ^ (Module.finrank ℝ E / 2 : ℝ) / ω) * ∫ x, ‖lower ω f x‖ ^ 2 := by
  have hZ := Z_pos (E := E) hω
  have gc : Continuous (g ω : E → ℝ) := by unfold g; fun_prop
  have gp : ∀ x : E, 0 < g ω x := fun x => exp_pos _
  have hg : ∀ x : E, g ω x * exp (ω / 2 * ‖x‖ ^ 2) = 1 := fun x => by unfold g; rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  let w : E → F := fun x => exp (ω / 2 * ‖x‖ ^ 2) • f x
  have hw : ContDiff ℝ 1 w := (((contDiff_const.mul (contDiff_norm_sq ℝ)).exp).smul hf)
  have gw : ∀ x, g ω x • w x = f x := fun x => by change g ω x • exp (ω / 2 * ‖x‖ ^ 2) • f x = f x; rw [smul_smul, hg, one_smul]
  have dw : ∀ x, g ω x • fderiv ℝ w x = lower ω f x := fun x => by
    have h1 : HasFDerivAt w (exp (ω / 2 * ‖x‖ ^ 2) • fderiv ℝ f x + (exp (ω / 2 * ‖x‖ ^ 2) • (ω • innerSL ℝ x)).smulRight (f x)) x :=
      (inv_deriv ω x).smul (hf.differentiable one_ne_zero x).hasFDerivAt
    rw [h1.fderiv]
    ext v
    simp only [lower, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_add, smul_smul, smul_eq_mul, ← mul_assoc, hg, one_mul, one_smul]
  -- the right side
  have li := lower_integrable hf hs ω
  have right : ∫⁻ u : E, ENNReal.ofReal (ρ ω u * ‖fderiv ℝ w u‖ ^ 2) = ENNReal.ofReal (∫ x, ‖lower ω f x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal li (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [← dw, norm_smul, mul_pow, Real.norm_of_nonneg (gp x).le, ← g_sq, sq (g ω x)]
  -- the left side
  let G : E → F := fun x => g ω x • f x
  have Gc : Continuous G := gc.smul hf.continuous
  have Gi : Integrable G := Gc.integrable_of_hasCompactSupport hs.smul_left
  have fi : Integrable fun x => ‖f x‖ ^ 2 := by
    have h1 : HasCompactSupport fun x => ‖f x‖ ^ 2 := hs.comp_left (g := fun v : F => ‖v‖ ^ 2) (by simp)
    exact (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport h1
  have ri := ρ_integrable (E := E) hω
  have i1 : Integrable fun p : E × E => ρ ω p.1 * ‖f p.2‖ ^ 2 := ri.mul_prod fi
  have i2 : Integrable fun p : E × E => ‖f p.1‖ ^ 2 * ρ ω p.2 := fi.mul_prod ri
  have i3 : Integrable fun p : E × E => inner ℝ (G p.1) (G p.2) := by
    refine (Gi.norm.mul_prod Gi.norm).mono' ((Gc.comp continuous_fst).inner (Gc.comp continuous_snd)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    exact norm_inner_le_norm _ _
  have expand : ∀ p : E × E, ρ ω p.1 * ρ ω p.2 * ‖w p.2 - w p.1‖ ^ 2 = ρ ω p.1 * ‖f p.2‖ ^ 2 + ‖f p.1‖ ^ 2 * ρ ω p.2 - 2 * inner ℝ (G p.1) (G p.2) := fun p => by
    have e1 : ‖f p.2‖ ^ 2 = ρ ω p.2 * ‖w p.2‖ ^ 2 := by rw [← gw p.2, norm_smul, mul_pow, Real.norm_of_nonneg (gp _).le, ← g_sq, sq (g ω p.2)]
    have e2 : ‖f p.1‖ ^ 2 = ρ ω p.1 * ‖w p.1‖ ^ 2 := by rw [← gw p.1, norm_smul, mul_pow, Real.norm_of_nonneg (gp _).le, ← g_sq, sq (g ω p.1)]
    have e3 : inner ℝ (G p.1) (G p.2) = ρ ω p.1 * ρ ω p.2 * inner ℝ (w p.2) (w p.1) := by
      have a1 : ∀ x, G x = ρ ω x • w x := fun x => by change g ω x • f x = _; rw [← g_sq, ← smul_smul, gw]
      rw [a1, a1, real_inner_smul_left, real_inner_smul_right, real_inner_comm (w p.1)]; ring
    rw [e1, e2, e3, norm_sub_sq_real]; ring
  have i4 : Integrable fun p : E × E => ρ ω p.1 * ρ ω p.2 * ‖w p.2 - w p.1‖ ^ 2 := by
    simp only [expand]; exact (i1.add i2).sub (i3.const_mul 2)
  have left : ∫ p : E × E, ρ ω p.1 * ρ ω p.2 * ‖w p.2 - w p.1‖ ^ 2 = 2 * (Z E ω * ∫ x, ‖f x‖ ^ 2) - 2 * ‖∫ x, G x‖ ^ 2 := by
    have j0 : ∫ p : E × E, ρ ω p.1 * ρ ω p.2 * ‖w p.2 - w p.1‖ ^ 2 = (∫ p : E × E, ρ ω p.1 * ‖f p.2‖ ^ 2) + (∫ p : E × E, ‖f p.1‖ ^ 2 * ρ ω p.2) - 2 * ∫ p : E × E, inner ℝ (G p.1) (G p.2) := by
      have i12 : Integrable fun p : E × E => ρ ω p.1 * ‖f p.2‖ ^ 2 + ‖f p.1‖ ^ 2 * ρ ω p.2 := i1.add i2
      rw [← integral_add i1 i2, ← integral_const_mul, ← integral_sub i12 (i3.const_mul 2)]
      exact integral_congr_ae (Filter.Eventually.of_forall expand)
    rw [j0]
    have j1 : ∫ p : E × E, ρ ω p.1 * ‖f p.2‖ ^ 2 = Z E ω * ∫ x, ‖f x‖ ^ 2 := integral_prod_mul (ρ ω) fun x => ‖f x‖ ^ 2
    have j2 : ∫ p : E × E, ‖f p.1‖ ^ 2 * ρ ω p.2 = (∫ x, ‖f x‖ ^ 2) * Z E ω := integral_prod_mul (fun x => ‖f x‖ ^ 2) (ρ ω)
    have j3 : ∫ p : E × E, inner ℝ (G p.1) (G p.2) = ‖∫ x, G x‖ ^ 2 := by
      rw [Measure.volume_eq_prod, integral_prod _ i3]
      have k1 : ∀ x, ∫ y, inner ℝ (G x) (G y) = inner ℝ (G x) (∫ y, G y) := fun x => integral_inner Gi (G x)
      simp only [k1]
      have k2 : ∫ x, inner ℝ (G x) (∫ y, G y) = inner ℝ (∫ y, G y) (∫ x, G x) := by
        rw [← integral_inner Gi]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
      rw [k2, real_inner_self_eq_norm_sq]
    rw [j1, j2, j3]; ring
  have main := pair_bound hw hω
  rw [right, ← ofReal_integral_eq_lintegral_ofReal i4 (Filter.Eventually.of_forall fun p => mul_nonneg (mul_nonneg (ρ_pos ω p.1).le (ρ_pos ω p.2).le) (sq_nonneg _)), left,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _))] at main
  change (∫ x, ‖f x‖ ^ 2) - ‖∫ x, G x‖ ^ 2 / Z E ω ≤ _
  have e : (∫ x, ‖f x‖ ^ 2) - ‖∫ x, G x‖ ^ 2 / Z E ω = (2 * (Z E ω * ∫ x, ‖f x‖ ^ 2) - 2 * ‖∫ x, G x‖ ^ 2) / (2 * Z E ω) := by field_simp
  rw [e, div_le_iff₀ (by positivity)]
  refine main.trans (le_of_eq ?_)
  field_simp; ring
end Gap

#print axioms gap
#print axioms turn_preserving
#print axioms moment_integral
#print axioms difference
#print axioms pair_bound
end
end FCP.GaussianGap
