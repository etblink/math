import OAI.MathematicalPhysics.BFSS.Cutoffs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! LOCAL CANDIDATE, not qualified. Differentiation of `t ↦ ⟨a_t, ψ⟩` for a family of test functions with uniformly bounded,
uniformly supported pointwise derivative and an arbitrary square-integrable `ψ`. -/
set_option autoImplicit false

namespace FCP.PairingDerivative
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData

variable {N : ℕ}

theorem pairing_integral (f : SmoothCore N) (ψ : FullL2 N) :
    inner ℂ (coreToL2 f) ψ = ∫ x, inner ℂ (f x) (ψ x) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coreToL2_ae f] with x hx
  rw [hx]

theorem pairing_integrable (f : SmoothCore N) (ψ : FullL2 N) :
    Integrable (fun x => inner ℂ (f x) (ψ x)) (volume : Measure (Boson N)) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (coreToL2 f) ψ).congr ?_
  filter_upwards [coreToL2_ae f] with x hx
  rw [hx]

theorem pairing_hasDerivAt (a b : ℝ → SmoothCore N) (ψ : FullL2 N) (C R : ℝ)
    (hd : ∀ t x, HasDerivAt (fun s => a s x) (b t x) t) (hC : ∀ t x, ‖b t x‖ ≤ C)
    (hR : ∀ t x, b t x ≠ 0 → ‖x‖ ≤ R) (t : ℝ) :
    HasDerivAt (fun s => inner ℂ (coreToL2 (a s)) ψ) (inner ℂ (coreToL2 (b t)) ψ) t := by
  let B : Set (Boson N) := Metric.closedBall 0 R
  let bound : Boson N → ℝ := B.indicator fun x => C * ‖ψ x‖
  have hψ : Integrable (fun x => C * ‖ψ x‖) (volume.restrict B) := by
    have hfin : IsFiniteMeasure ((volume : Measure (Boson N)).restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact (((Lp.memLp ψ).restrict B).integrable one_le_two).norm.const_mul C
  have hb : Integrable bound volume := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr hψ
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Boson N)))
    (F := fun s x => inner ℂ (a s x) (ψ x)) (F' := fun s x => inner ℂ (b s x) (ψ x)) (x₀ := t) (s := Set.univ)
    (bound := bound) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (pairing_integrable (a s) ψ).aestronglyMeasurable)
    (pairing_integrable (a t) ψ) (pairing_integrable (b t) ψ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s _ => by
      by_cases h0 : b s x = 0
      · rw [h0, inner_zero_left, norm_zero]
        have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC s x)
        exact Set.indicator_nonneg (fun y _ => mul_nonneg hC0 (norm_nonneg _)) x
      · have hx : x ∈ B := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hR s x h0
        simp only [bound, Set.indicator_of_mem hx]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC s x) (norm_nonneg _)))
    hb
    (Filter.Eventually.of_forall fun x s _ => by
      have k := (hd s x).inner ℂ (hasDerivAt_const s (ψ x))
      simpa only [inner_zero_right, zero_add] using k)).2
  simpa only [pairing_integral] using h

/-- If every derivative pairs to zero, the pairing is constant. -/
theorem pairing_constant (a b : ℝ → SmoothCore N) (ψ : FullL2 N) (C R : ℝ)
    (hd : ∀ t x, HasDerivAt (fun s => a s x) (b t x) t) (hC : ∀ t x, ‖b t x‖ ≤ C)
    (hR : ∀ t x, b t x ≠ 0 → ‖x‖ ≤ R) (h0 : ∀ t, inner ℂ (coreToL2 (b t)) ψ = 0) (t : ℝ) :
    inner ℂ (coreToL2 (a t)) ψ = inner ℂ (coreToL2 (a 0)) ψ :=
  is_const_of_deriv_eq_zero (fun s => (pairing_hasDerivAt a b ψ C R hd hC hR s).differentiableAt)
    (fun s => (pairing_hasDerivAt a b ψ C R hd hC hR s).deriv.trans (h0 s)) t 0

#print axioms pairing_hasDerivAt
#print axioms pairing_constant
end
end FCP.PairingDerivative
