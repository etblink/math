import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! LOCAL CANDIDATE, not qualified. Smoothing with the polynomial kernel `(1 - |x - y|²/R²)ⁿ`.

For `f` continuous with support in `|y| ≤ r`, the function `x ↦ I_n⁻¹ ∫ (1 - |x-y|²/R²)ⁿ f(y) dy` converges to `f(x)` at every `|x| ≤ ρ` if `R > ρ + r`, is bounded there by
`sup |f|`, and its directional derivatives are the smoothings of the derivatives of `f`. It is a polynomial in `x`; that is used elsewhere. Pure analysis. -/
set_option autoImplicit false

namespace FCP.KernelSmoothing
noncomputable section
open MeasureTheory Filter Topology Metric

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `1 - |z|²/R²`. -/
def base (R : ℝ) (z : E) : ℝ := 1 - ‖z‖ ^ 2 / R ^ 2

/-- The normalisation. -/
def mass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (R t : ℝ) (n : ℕ) : ℝ :=
  ∫ z in closedBall (0 : E) t, base R z ^ n

/-- The smoothed function. -/
def smooth (R t : ℝ) (n : ℕ) (f : E → F) (x : E) : F := (mass E R t n)⁻¹ • ∫ y, base R (x - y) ^ n • f y

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem base_continuous (R : ℝ) : Continuous (base R : E → ℝ) := by unfold base; fun_prop

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem base_nonneg {R t : ℝ} (hR : 0 < R) (ht : t ≤ R) {z : E} (hz : z ∈ closedBall (0 : E) t) : 0 ≤ base R z := by
  have h1 : ‖z‖ ≤ R := (mem_closedBall_zero_iff.mp hz).trans ht
  have h2 : ‖z‖ ^ 2 / R ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  unfold base; linarith

theorem smooth_swap (R t : ℝ) (n : ℕ) (f : E → F) (x : E) : smooth R t n f x = (mass E R t n)⁻¹ • ∫ z, base R z ^ n • f (x - z) := by
  unfold smooth
  rw [← integral_sub_left_eq_self (fun z => base R z ^ n • f (x - z)) volume x]
  simp only [sub_sub_cancel]

/-- For `|x| ≤ ρ` only `|z| ≤ ρ + r` matters. -/
theorem smooth_local {R t r ρ : ℝ} (ht : ρ + r ≤ t) (n : ℕ) {f : E → F} (hf : ∀ y, f y ≠ 0 → ‖y‖ ≤ r) {x : E} (hx : ‖x‖ ≤ ρ) :
    smooth R t n f x = (mass E R t n)⁻¹ • ∫ z in closedBall (0 : E) t, base R z ^ n • f (x - z) := by
  rw [smooth_swap, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  have h : f (x - z) = 0 := by
    by_contra h0
    refine hz (mem_closedBall_zero_iff.mpr ?_)
    have h1 := norm_sub_norm_le z x
    rw [norm_sub_rev] at h1
    linarith [hf _ h0]
  rw [h, smul_zero]

/-- **Pointwise convergence.** -/
theorem smooth_tendsto [CompleteSpace F] {R t r ρ : ℝ} (ht : ρ + r ≤ t) (ht0 : 0 < t) (htR : t < R) {f : E → F} (hc : Continuous f) (hf : ∀ y, f y ≠ 0 → ‖y‖ ≤ r) {x : E}
    (hx : ‖x‖ ≤ ρ) : Tendsto (fun n => smooth R t n f x) atTop (𝓝 (f x)) := by
  have hR : 0 < R := ht0.trans htR
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn (μ := (volume : Measure E)) (s := closedBall (0 : E) t) (x₀ := 0)
    (c := base R) (g := fun z => f (x - z)) (isCompact_closedBall _ _) (base_continuous R).continuousOn (fun y _ hy => by
      have : 0 < ‖y‖ ^ 2 / R ^ 2 := div_pos (pow_pos (norm_pos_iff.mpr hy) 2) (by positivity)
      unfold base; rw [norm_zero]; norm_num; exact this) (fun y hy => base_nonneg hR htR.le hy) (by unfold base; rw [norm_zero]; norm_num)
    (subset_closure (by rw [interior_closedBall _ ht0.ne']; exact mem_ball_self ht0)) (hc.comp (continuous_const.sub continuous_id)).continuousOn
  rw [sub_zero] at h
  exact h.congr fun n => (smooth_local ht n hf hx).symm

theorem mass_pos {R t : ℝ} (ht0 : 0 < t) (htR : t < R) (n : ℕ) : 0 < mass E R t n := by
  have hR : 0 < R := ht0.trans htR
  have hi : IntegrableOn (fun z : E => base R z ^ n) (closedBall 0 t) := ((base_continuous R).pow n).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall fun z hz => pow_nonneg (base_nonneg hR htR.le hz) n)) hi).mpr ?_
  have hsub : ball (0 : E) t ⊆ Function.support (fun z : E => base R z ^ n) ∩ closedBall 0 t := fun z hz => ⟨by
    have h1 : ‖z‖ < R := (mem_ball_zero_iff.mp hz).trans htR
    have h2 : ‖z‖ ^ 2 / R ^ 2 < 1 := (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero)
    have h3 : 0 < base R z := by unfold base; linarith
    exact (pow_pos h3 n).ne', ball_subset_closedBall hz⟩
  exact (measure_ball_pos volume (0 : E) ht0).trans_le (measure_mono hsub)

/-- **Uniform bound.** -/
theorem smooth_bound {R t r ρ B : ℝ} (ht : ρ + r ≤ t) (ht0 : 0 < t) (htR : t < R) {f : E → F} (hf : ∀ y, f y ≠ 0 → ‖y‖ ≤ r) (hB : ∀ y, ‖f y‖ ≤ B) {x : E} (hx : ‖x‖ ≤ ρ) (n : ℕ) :
    ‖smooth R t n f x‖ ≤ B := by
  have hR : 0 < R := ht0.trans htR
  have hm := mass_pos (E := E) ht0 htR n
  have hi : IntegrableOn (fun z : E => base R z ^ n) (closedBall 0 t) := ((base_continuous R).pow n).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [smooth_local ht n hf hx, norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_le_iff₀ hm]
  refine (norm_integral_le_of_norm_le (g := fun z => base R z ^ n * B) (hi.mul_const B) ((ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall fun z hz => ?_))).trans
    (le_of_eq (integral_mul_const _ _))
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (base_nonneg hR htR.le hz) n)]
  exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg (base_nonneg hR htR.le hz) n)

/-- **Derivatives pass to `f`.** -/
theorem smooth_fderiv (R t : ℝ) (n : ℕ) {f : E → F} (hs : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (x : E) :
    DifferentiableAt ℝ (smooth R t n f) x ∧ ∀ v, fderiv ℝ (smooth R t n f) x v = smooth R t n (fun y => fderiv ℝ f y v) x := by
  have hl : LocallyIntegrable (fun z : E => base R z ^ n) volume := ((base_continuous R).pow n).locallyIntegrable
  have h := hs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hl hf x
  have e : smooth R t n f = fun x => (mass E R t n)⁻¹ • (convolution (fun z : E => base R z ^ n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume) x := funext fun x => smooth_swap R t n f x
  have h2 : HasFDerivAt (smooth R t n f) ((mass E R t n)⁻¹ • (convolution (fun z : E => base R z ^ n) (fderiv ℝ f)
      (ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) volume) x) x := by rw [e]; exact h.const_smul (mass E R t n)⁻¹
  refine ⟨h2.differentiableAt, fun v => ?_⟩
  rw [h2.fderiv, smooth_swap, _root_.smul_apply]
  congr 1
  exact convolution_precompR_apply _ hl (hs.fderiv ℝ) (hf.continuous_fderiv one_ne_zero) x v

/-- **Orthogonal maps pass through the smoothing.** -/
theorem smooth_equivariant (R t : ℝ) (n : ℕ) {f : E → F} (B : E ≃ₗᵢ[ℝ] E) (U : F ≃L[ℝ] F) (hf : ∀ y, f (B y) = U (f y)) (x : E) :
    smooth R t n f (B x) = U (smooth R t n f x) := by
  unfold smooth
  rw [map_smul, ← ContinuousLinearEquiv.integral_comp_comm, ← B.measurePreserving.integral_comp B.toHomeomorph.measurableEmbedding]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change base R (B x - B y) ^ n • f (B y) = U (base R (x - y) ^ n • f y)
  rw [hf, map_smul]
  unfold base
  rw [← map_sub, B.norm_map]

#print axioms smooth_tendsto
#print axioms smooth_equivariant
#print axioms smooth_bound
#print axioms smooth_fderiv
end
end FCP.KernelSmoothing
