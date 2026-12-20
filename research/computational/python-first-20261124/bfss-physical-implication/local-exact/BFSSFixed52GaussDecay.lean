import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! FIXED52 trial regularity, part 1: derivative bounds for Gaussian-type functions.

If `g` is smooth and `fderiv g x = g x • ℓ x` for a continuous linear `ℓ : E →L (E →L ℝ)`, then
`‖Dⁿ g x‖ ≤ K n Λ · (1 + ‖x‖)ⁿ · |g x|` whenever `‖ℓ‖ ≤ Λ`, with `K n Λ = (2 (Λ + 1))^(n²)`
(`gauss_deriv_bound`). The constant depends only on `n` and `Λ`, which gives uniformity over
compact families. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52GaussDecay

noncomputable section

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The recursive constant. -/
def K (n : ℕ) (Λ : ℝ) : ℝ := (2 * (Λ + 1)) ^ (n * n)

theorem K_one_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (n : ℕ) : 1 ≤ K n Λ :=
  one_le_pow₀ (by linarith)

theorem K_mono {Λ : ℝ} (hΛ : 0 ≤ Λ) {i n : ℕ} (h : i ≤ n) : K i Λ ≤ K n Λ :=
  pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul h h)

theorem K_succ {Λ : ℝ} (hΛ : 0 ≤ Λ) (m : ℕ) : 2 ^ m * K m Λ * Λ ≤ K (m + 1) Λ := by
  have h2 : (1 : ℝ) ≤ 2 * (Λ + 1) := by linarith
  have e : (m + 1) * (m + 1) = m * m + m + (m + 1) := by ring
  rw [K, K, e, pow_add, pow_add]
  have h3 : (2 : ℝ) ^ m ≤ (2 * (Λ + 1)) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h4 : Λ ≤ (2 * (Λ + 1)) ^ (m + 1) := by
    calc Λ ≤ 2 * (Λ + 1) := by linarith
      _ = (2 * (Λ + 1)) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h2 (by omega)
  have hK : 0 ≤ (2 * (Λ + 1)) ^ (m * m) := by positivity
  calc 2 ^ m * (2 * (Λ + 1)) ^ (m * m) * Λ
      ≤ (2 * (Λ + 1)) ^ m * (2 * (Λ + 1)) ^ (m * m) * (2 * (Λ + 1)) ^ (m + 1) := by
        gcongr
    _ = _ := by ring

/-- Iterated derivatives of a continuous linear map. -/
theorem norm_iteratedFDeriv_clm (ℓ : E →L[ℝ] E →L[ℝ] ℝ) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j ℓ x‖ ≤ ‖ℓ‖ * (1 + ‖x‖) := by
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    calc ‖ℓ x‖ ≤ ‖ℓ‖ * ‖x‖ := ℓ.le_opNorm x
      _ ≤ _ := by gcongr; linarith
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ (ℓ : E → E →L[ℝ] ℝ) = fun _ => ℓ := by
      funext y
      exact ℓ.fderiv
    rw [hf]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have : 0 ≤ ‖ℓ‖ * ‖x‖ := by positivity
      nlinarith
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
      positivity

/-- **Gaussian-type derivative bound.** -/
theorem gauss_deriv_bound (g : E → ℝ) (ℓ : E →L[ℝ] E →L[ℝ] ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hℓ : ‖ℓ‖ ≤ Λ)
    (hg : ContDiff ℝ ∞ g) (hd : ∀ x, fderiv ℝ g x = g x • ℓ x) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n g x‖ ≤ K n Λ * (1 + ‖x‖) ^ n * |g x| := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, K]
      simp
    | succ m =>
      rw [← norm_iteratedFDeriv_fderiv]
      have hfd : fderiv ℝ g = fun y => ContinuousLinearMap.lsmul ℝ ℝ (g y) (ℓ y) := by
        funext y
        rw [hd y]
        rfl
      rw [hfd]
      have hB := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ).norm_iteratedFDeriv_le_of_bilinear
        hg ℓ.contDiff x (n := m) (by exact_mod_cast le_top)
      have hl : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_lsmul_le
      have hx : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
      have hterm : ∀ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (m - i) ℓ x‖ ≤
            (m.choose i : ℝ) * (K m Λ * (1 + ‖x‖) ^ m * |g x| * (Λ * (1 + ‖x‖))) := by
        intro i hi
        have hi' : i < m + 1 := Finset.mem_range.mp hi
        have h1 := ih i hi'
        have h2 := norm_iteratedFDeriv_clm ℓ (m - i) x
        have hK0 : 0 ≤ K m Λ := le_trans zero_le_one (K_one_le hΛ m)
        have h3 : K i Λ * (1 + ‖x‖) ^ i * |g x| ≤ K m Λ * (1 + ‖x‖) ^ m * |g x| :=
          mul_le_mul_of_nonneg_right (mul_le_mul (K_mono hΛ (by omega))
            (pow_le_pow_right₀ hx (by omega)) (by positivity) hK0) (abs_nonneg _)
        have h4 : ‖ℓ‖ * (1 + ‖x‖) ≤ Λ * (1 + ‖x‖) :=
          mul_le_mul_of_nonneg_right hℓ (by positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (h1.trans h3) (h2.trans h4) (norm_nonneg _)
          (by positivity)) (Nat.cast_nonneg _)
      calc _ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ)‖ *
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ *
              ‖iteratedFDeriv ℝ (m - i) ℓ x‖ := hB
        _ ≤ 1 * ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * (K m Λ * (1 + ‖x‖) ^ m * |g x| * (Λ * (1 + ‖x‖))) :=
          mul_le_mul hl (Finset.sum_le_sum hterm) (Finset.sum_nonneg fun i _ => by positivity)
            zero_le_one
        _ = 2 ^ m * K m Λ * Λ * (1 + ‖x‖) ^ (m + 1) * |g x| := by
          rw [one_mul, ← Finset.sum_mul]
          have hs : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = 2 ^ m := by
            exact_mod_cast Nat.sum_range_choose m
          rw [hs]
          ring
        _ ≤ K (m + 1) Λ * (1 + ‖x‖) ^ (m + 1) * |g x| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (K_succ hΛ m) (by positivity))
            (abs_nonneg _)

/-! ### Smooth compact-parameter averages -/

section Average

open MeasureTheory Metric Filter Set
open scoped Topology

/-- Compact parameter differentiation, values in any Banach space. -/
theorem compact_average_hasFDerivAt {H S G : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    (F : H → S → G) (F' : H → S → H →L[ℝ] G)
    (hF : Continuous (fun z : H × S => F z.1 z.2))
    (hD : Continuous (fun z : H × S => F' z.1 z.2))
    (hdiff : ∀ x n, HasFDerivAt (fun y => F y n) (F' x n) x) (x : H) :
    HasFDerivAt (fun y => ∫ n, F y n ∂μ) (∫ n, F' x n ∂μ) x := by
  have hk : IsCompact (closedBall x 1 ×ˢ (univ : Set S)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨C, hC⟩ := hk.bddAbove_image hD.norm.continuousOn
  have hcont (y : H) : Continuous (F y) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hdcont : Continuous (F' x) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hb : ∀ᵐ n ∂μ, ∀ y ∈ ball x 1, ‖F' y n‖ ≤ C :=
    Eventually.of_forall fun n y hy =>
      hC (mem_image_of_mem _ (show (y, n) ∈ closedBall x 1 ×ˢ (univ : Set S) from
        ⟨ball_subset_closedBall hy, mem_univ n⟩))
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun y => (hcont y).aestronglyMeasurable
  have hint : Integrable (F x) μ :=
    (hcont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff' : ∀ᵐ n ∂μ, ∀ y ∈ ball x 1, HasFDerivAt (fun z => F z n) (F' y n) y :=
    Eventually.of_forall fun n y _ => hdiff y n
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := F) (F' := F') (bound := fun _ => C)
    (ball_mem_nhds x (by norm_num)) hmeas hint hdcont.aestronglyMeasurable hb
    (integrable_const C) hdiff'

variable {Y S : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Hj : E × Y → ℝ) (ι : S → Y)

/-- The parameter slice. -/
def slice (s : S) (x : E) : ℝ := Hj (x, ι s)

theorem slice_contDiff (hH : ContDiff ℝ ∞ Hj) (s : S) : ContDiff ℝ ∞ (slice Hj ι s) :=
  hH.comp (contDiff_id.prodMk contDiff_const)

theorem iteratedFDeriv_slice (hH : ContDiff ℝ ∞ Hj) (n : ℕ) (s : S) (x : E) :
    iteratedFDeriv ℝ n (slice Hj ι s) x =
      (iteratedFDeriv ℝ n Hj (x, ι s)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E Y) := by
  have h : slice Hj ι s = (fun z : E × Y => Hj (z + ((0 : E), ι s))) ∘ ContinuousLinearMap.inl ℝ E Y := by
    funext y
    simp [slice]
  have hf : ContDiff ℝ ∞ (fun z : E × Y => Hj (z + ((0 : E), ι s))) :=
    hH.comp (contDiff_id.add contDiff_const)
  rw [h, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf x (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  simp

variable [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] [ProperSpace E]
  (μ : Measure S) [IsFiniteMeasure μ]

omit [CompactSpace S] [MeasurableSpace S] [BorelSpace S] [ProperSpace E] in
theorem iteratedFDeriv_slice_continuous (hH : ContDiff ℝ ∞ Hj) (hι : Continuous ι) (n : ℕ) :
    Continuous fun z : E × S => iteratedFDeriv ℝ n (slice Hj ι z.2) z.1 := by
  simp_rw [iteratedFDeriv_slice Hj ι hH]
  exact (ContinuousMultilinearMap.continuous_precomp _).comp
    ((hH.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_fst.prodMk (hι.comp continuous_snd)))

/-- **Smooth averages.** The average of a smooth family has iterated derivatives equal to the
averages of the slices' iterated derivatives. -/
theorem iteratedFDeriv_average (hH : ContDiff ℝ ∞ Hj) (hι : Continuous ι) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => ∫ s, slice Hj ι s x ∂μ) =
      fun x => ∫ s, iteratedFDeriv ℝ n (slice Hj ι s) x ∂μ := by
  induction n with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp]
    simp only [Function.comp_apply, iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) _).symm
  | succ m ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih]
    have hd : HasFDerivAt (fun y => ∫ s, iteratedFDeriv ℝ m (slice Hj ι s) y ∂μ)
        (∫ s, fderiv ℝ (iteratedFDeriv ℝ m (slice Hj ι s)) x ∂μ) x := by
      refine compact_average_hasFDerivAt μ (fun y s => iteratedFDeriv ℝ m (slice Hj ι s) y)
        (fun y s => fderiv ℝ (iteratedFDeriv ℝ m (slice Hj ι s)) y)
        ((iteratedFDeriv_slice_continuous Hj ι hH hι m))
        ?_ (fun y s => ?_) x
      · have h1 := iteratedFDeriv_slice_continuous Hj ι hH hι (m + 1)
        simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply] at h1
        have h2 := (LinearIsometryEquiv.continuous
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ)).comp h1
        simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using h2
      · exact ((slice_contDiff Hj ι hH s).differentiable_iteratedFDeriv
          (by exact_mod_cast WithTop.coe_lt_top _) y).hasFDerivAt
    rw [hd.fderiv]
    have e := ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ).symm.toContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
      (fun s => fderiv ℝ (iteratedFDeriv ℝ m (slice Hj ι s)) x) (μ := μ))
    exact e.symm

theorem average_contDiff (hH : ContDiff ℝ ∞ Hj) (hι : Continuous ι) :
    ContDiff ℝ ∞ (fun x => ∫ s, slice Hj ι s x ∂μ) := by
  apply contDiff_of_differentiable_iteratedFDeriv
  intro m _
  rw [iteratedFDeriv_average Hj ι μ hH hι m]
  intro x
  refine (compact_average_hasFDerivAt μ (fun y s => iteratedFDeriv ℝ m (slice Hj ι s) y)
    (fun y s => fderiv ℝ (iteratedFDeriv ℝ m (slice Hj ι s)) y)
    (iteratedFDeriv_slice_continuous Hj ι hH hι m) ?_ (fun y s => ?_) x).differentiableAt
  · have h1 := iteratedFDeriv_slice_continuous Hj ι hH hι (m + 1)
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply] at h1
    have h2 := (LinearIsometryEquiv.continuous
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ)).comp h1
    simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using h2
  · exact ((slice_contDiff Hj ι hH s).differentiable_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top _) y).hasFDerivAt

end Average

/-- Polynomials are dominated by Gaussians. -/
theorem poly_gauss_bound {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m * Real.exp (-β * t ^ 2) ≤ C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, fun t _ => ?_⟩
    rw [pow_zero, one_mul, Real.exp_le_one_iff]
    nlinarith [sq_nonneg t]
  set c : ℝ := max 1 (m / β)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcm : (m : ℝ) / β ≤ c := le_max_right _ _
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨2 ^ m * c ^ m, fun t ht => ?_⟩
  have h1 : (1 + t) ^ m ≤ ((1 + t) ^ 2) ^ m := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
  have h3 : 1 + t ^ 2 ≤ c * (1 + β * t ^ 2 / m) := by
    have : t ^ 2 ≤ c * (β * t ^ 2 / m) := by
      have hk : 1 ≤ c * β / m := by
        rw [le_div_iff₀ hmpos, one_mul]
        calc (m : ℝ) = m / β * β := by field_simp
          _ ≤ c * β := mul_le_mul_of_nonneg_right hcm hβ.le
      calc t ^ 2 = 1 * t ^ 2 := (one_mul _).symm
        _ ≤ (c * β / m) * t ^ 2 := mul_le_mul_of_nonneg_right hk (sq_nonneg t)
        _ = c * (β * t ^ 2 / m) := by ring
    nlinarith
  have h4 : (1 + β * t ^ 2 / m) ^ m ≤ Real.exp (β * t ^ 2) := by
    calc (1 + β * t ^ 2 / m) ^ m ≤ (Real.exp (β * t ^ 2 / m)) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (β * t ^ 2 / m)]
      _ = Real.exp (β * t ^ 2) := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have h5 : (1 + t) ^ m ≤ 2 ^ m * c ^ m * Real.exp (β * t ^ 2) := by
    calc (1 + t) ^ m ≤ ((1 + t) ^ 2) ^ m := h1
      _ ≤ (2 * (1 + t ^ 2)) ^ m := pow_le_pow_left₀ (by positivity) h2 m
      _ ≤ (2 * (c * (1 + β * t ^ 2 / m))) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = 2 ^ m * c ^ m * (1 + β * t ^ 2 / m) ^ m := by rw [mul_pow, mul_pow]; ring
      _ ≤ 2 ^ m * c ^ m * Real.exp (β * t ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  calc (1 + t) ^ m * Real.exp (-β * t ^ 2)
      ≤ 2 ^ m * c ^ m * Real.exp (β * t ^ 2) * Real.exp (-β * t ^ 2) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = 2 ^ m * c ^ m := by
        rw [mul_assoc, ← Real.exp_add]
        simp

section Schwartz

open MeasureTheory

variable {Y S : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] [ProperSpace E]
  (μ : Measure S) [IsFiniteMeasure μ] (Hj : E × Y → ℝ) (ι : S → Y)

/-- **Schwartz decay of Gaussian-type averages.** -/
theorem average_decay (hH : ContDiff ℝ ∞ Hj) (hι : Continuous ι) (ℓ : S → E →L[ℝ] E →L[ℝ] ℝ)
    {Λ β : ℝ} (hΛ : 0 ≤ Λ) (hβ : 0 < β) (hℓ : ∀ s, ‖ℓ s‖ ≤ Λ)
    (hd : ∀ s x, fderiv ℝ (slice Hj ι s) x = slice Hj ι s x • ℓ s x)
    (hg : ∀ s x, |slice Hj ι s x| ≤ Real.exp (-β * ‖x‖ ^ 2)) (k n : ℕ) :
    ∃ C : ℝ, ∀ x : E, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => ∫ s, slice Hj ι s x ∂μ) x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := poly_gauss_bound hβ (k + n)
  refine ⟨μ.real Set.univ * K n Λ * C₀, fun x => ?_⟩
  rw [iteratedFDeriv_average Hj ι μ hH hι n]
  have hb : ∀ s, ‖iteratedFDeriv ℝ n (slice Hj ι s) x‖ ≤
      K n Λ * (1 + ‖x‖) ^ n * Real.exp (-β * ‖x‖ ^ 2) := fun s =>
    (gauss_deriv_bound _ (ℓ s) hΛ (hℓ s) (slice_contDiff Hj ι hH s) (hd s) n x).trans
      (mul_le_mul_of_nonneg_left (hg s x) (by
        have := K_one_le hΛ n
        positivity))
  have hI := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hb)
  have hx : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
  have hK : 0 ≤ K n Λ := le_trans zero_le_one (K_one_le hΛ n)
  have hpg := hC₀ ‖x‖ (norm_nonneg _)
  calc ‖x‖ ^ k * ‖∫ s, iteratedFDeriv ℝ n (slice Hj ι s) x ∂μ‖
      ≤ (1 + ‖x‖) ^ k * (K n Λ * (1 + ‖x‖) ^ n * Real.exp (-β * ‖x‖ ^ 2) * μ.real Set.univ) :=
        mul_le_mul hx hI (norm_nonneg _) (by positivity)
    _ = μ.real Set.univ * K n Λ * ((1 + ‖x‖) ^ (k + n) * Real.exp (-β * ‖x‖ ^ 2)) := by
        rw [pow_add]; ring
    _ ≤ μ.real Set.univ * K n Λ * C₀ :=
        mul_le_mul_of_nonneg_left hpg (by positivity)

/-- The Gaussian-type average as a Schwartz function. -/
def averageSchwartz (hH : ContDiff ℝ ∞ Hj) (hι : Continuous ι) (ℓ : S → E →L[ℝ] E →L[ℝ] ℝ)
    {Λ β : ℝ} (hΛ : 0 ≤ Λ) (hβ : 0 < β) (hℓ : ∀ s, ‖ℓ s‖ ≤ Λ)
    (hd : ∀ s x, fderiv ℝ (slice Hj ι s) x = slice Hj ι s x • ℓ s x)
    (hg : ∀ s x, |slice Hj ι s x| ≤ Real.exp (-β * ‖x‖ ^ 2)) : SchwartzMap E ℝ where
  toFun x := ∫ s, slice Hj ι s x ∂μ
  smooth' := average_contDiff Hj ι μ hH hι
  decay' k n := average_decay μ Hj ι hH hι ℓ hΛ hβ hℓ hd hg k n

end Schwartz

end

#print axioms gauss_deriv_bound
#print axioms average_decay
#print axioms iteratedFDeriv_average
#print axioms average_contDiff

end FCP.BFSSFixed52GaussDecay
