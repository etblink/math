import BFSSFixed52ScalarMargin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Exact finite-sum formula for the one-variable orientation moments of FIXED52. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52OrientationMoment

open Set MeasureTheory
open FCP.BFSSFixed52ScalarMargin

private def delta (d p t : ℝ) : ℝ := d - p * t ^ 2

private noncomputable def substitution (d p t : ℝ) : ℝ := t / Real.sqrt (delta d p t)

private theorem delta_pos {d p t : ℝ} (hp : 0 ≤ p) (hgap : 0 < d - p)
    (ht : t ∈ uIcc (0 : ℝ) 1) : 0 < delta d p t := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have hsq : t ^ 2 ≤ 1 := by
    rw [pow_two]
    have hmul : t * t ≤ t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 ht.1
    exact hmul.trans ht.2
  have hmul := mul_le_mul_of_nonneg_left hsq hp
  unfold delta
  linarith

private theorem transformed_weight {d p t : ℝ} (hd : 0 < d) (ht : 0 < delta d p t)
    (r n : ℕ) :
    t ^ (2 * r) / (delta d p t ^ (r + n + 1) * Real.sqrt (delta d p t)) =
      (substitution d p t ^ (2 * r) * (1 + p * substitution d p t ^ 2) ^ n /
        d ^ (n + 1)) * (d / Real.sqrt (delta d p t) ^ 3) := by
  let s := Real.sqrt (delta d p t)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
  have hsq : s ^ 2 = delta d p t := Real.sq_sqrt ht.le
  have hbase : 1 + p * (t / s) ^ 2 = d / s ^ 2 := by
    field_simp [hs]
    unfold delta at hsq
    nlinarith only [hsq]
  change t ^ (2 * r) / (delta d p t ^ (r + n + 1) * s) =
    ((t / s) ^ (2 * r) * (1 + p * (t / s) ^ 2) ^ n / d ^ (n + 1)) * (d / s ^ 3)
  have hden : (s ^ 2) ^ (r + n + 1) * s = s ^ (2 * r) * (s ^ 2) ^ n * s ^ 3 := by
    rw [pow_succ (s ^ 2), pow_add (s ^ 2), ← pow_mul s 2 r]
    ring
  rw [hbase, ← hsq, hden, div_pow, div_pow, pow_succ d n]
  field_simp [hs, ne_of_gt hd]

private theorem integral_polynomial (p b : ℝ) (r n : ℕ) :
    (∫ y in (0 : ℝ)..b, y ^ (2 * r) * (1 + p * y ^ 2) ^ n) =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℕ) : ℝ) * p ^ j * (b ^ (2 * (r + j) + 1) / (2 * (r + j) + 1 : ℕ)) := by
  have hexpand (y : ℝ) : y ^ (2 * r) * (1 + p * y ^ 2) ^ n =
      ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * p ^ j * y ^ (2 * (r + j)) := by
    rw [add_comm (1 : ℝ), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow, mul_one, mul_pow, ← pow_mul, Nat.mul_add, pow_add]
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have he : 2 * (r + j) + 1 ≠ 0 := by omega
    rw [zero_pow he, sub_zero]
    push_cast
    rfl
  · intro j _
    exact ((continuous_id.pow (2 * (r + j))).const_mul _).intervalIntegrable _ _

/-- Exact orientation integral in the polynomial range of the Gaussian moment expansion. -/
theorem orientation_moment_eq_sum {d p : ℝ} (hp : 0 ≤ p) (hgap : 0 < d - p)
    (r n : ℕ) :
    (∫ t in (0 : ℝ)..1,
      t ^ (2 * r) / ((d - p * t ^ 2) ^ (r + n + 1) * Real.sqrt (d - p * t ^ 2))) =
      (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * p ^ j /
        ((2 * (r + j) + 1 : ℕ) * (d - p) ^ (r + j))) /
        (d ^ (n + 1) * Real.sqrt (d - p)) := by
  have hd : 0 < d := by linarith
  have hchange : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (substitution d p)
      (d / Real.sqrt (delta d p t) ^ 3) t := by
    intro t ht
    exact orientation_substitution_hasDerivAt (delta_pos hp hgap ht)
  have hcont : ContinuousOn (fun t : ℝ => d / Real.sqrt (delta d p t) ^ 3) (uIcc 0 1) := by
    apply continuousOn_const.div
    · unfold delta
      fun_prop
    · intro t ht
      exact pow_ne_zero _ (ne_of_gt (Real.sqrt_pos.2 (delta_pos hp hgap ht)))
  let g : ℝ → ℝ := fun y => y ^ (2 * r) * (1 + p * y ^ 2) ^ n / d ^ (n + 1)
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  change (∫ t in (0 : ℝ)..1, t ^ (2 * r) / (delta d p t ^ (r + n + 1) *
    Real.sqrt (delta d p t))) = _
  calc
    _ = ∫ t in (0 : ℝ)..1, (g ∘ substitution d p) t * (d / Real.sqrt (delta d p t) ^ 3) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact transformed_weight hd (delta_pos hp hgap ht) r n
    _ = ∫ y in substitution d p 0..substitution d p 1, g y :=
      intervalIntegral.integral_comp_mul_deriv hchange hcont hg
    _ = _ := by
      simp only [substitution, delta, zero_div, one_pow, mul_one, g, intervalIntegral.integral_div]
      rw [integral_polynomial]
      let s := Real.sqrt (d - p)
      have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hgap)
      have hsq : s ^ 2 = d - p := Real.sq_sqrt hgap.le
      change (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * p ^ j *
        ((1 / s) ^ (2 * (r + j) + 1) / (2 * (r + j) + 1 : ℕ))) / d ^ (n + 1) = _
      have hsum :
          (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * p ^ j *
            ((1 / s) ^ (2 * (r + j) + 1) / (2 * (r + j) + 1 : ℕ))) =
          (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * p ^ j /
            ((2 * (r + j) + 1 : ℕ) * (d - p) ^ (r + j))) / s := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        have hmon : (1 / s) ^ (2 * (r + j) + 1) = 1 / ((d - p) ^ (r + j) * s) := by
          rw [div_pow, one_pow, pow_succ s, pow_mul s, hsq]
        rw [hmon]
        have hj : (((2 * (r + j) + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [hs, hj, ne_of_gt hgap]
      rw [hsum, mul_comm (d ^ (n + 1)), div_mul_eq_div_div]

/-- The normalized uniform orientation integral uses the same finite sum. -/
theorem uniform_orientation_moment_eq_sum {d p : ℝ} (hp : 0 ≤ p) (hgap : 0 < d - p)
    (r n : ℕ) :
    (∫ t in (-1 : ℝ)..1,
      t ^ (2 * r) / ((d - p * t ^ 2) ^ (r + n + 1) * Real.sqrt (d - p * t ^ 2))) / 2 =
      (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * p ^ j /
        ((2 * (r + j) + 1 : ℕ) * (d - p) ^ (r + j))) /
        (d ^ (n + 1) * Real.sqrt (d - p)) := by
  let f : ℝ → ℝ := fun t => t ^ (2 * r) /
    (delta d p t ^ (r + n + 1) * Real.sqrt (delta d p t))
  have hEven (t : ℝ) : f (-t) = f t := by
    simp only [f, delta, pow_mul (-t) 2 r, pow_mul t 2 r, neg_sq]
  have hf : ContinuousOn f (Icc (-1 : ℝ) 1) := by
    apply ContinuousOn.div
    · fun_prop
    · unfold delta
      fun_prop
    · intro t ht
      have habs : |t| ∈ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact ⟨abs_nonneg _, abs_le.mpr ht⟩
      have hpos : 0 < delta d p t := by simpa only [delta, sq_abs] using delta_pos hp hgap habs
      exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hpos)) (ne_of_gt (Real.sqrt_pos.2 hpos))
  have hneg : IntervalIntegrable f volume (-1) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact hf.mono (fun _ hx => ⟨hx.1, hx.2.trans (by norm_num)⟩)
  have hpos : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hf.mono (fun _ hx => ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩)
  have hs : (∫ t in (-1 : ℝ)..0, f t) = ∫ t in (0 : ℝ)..1, f t := by
    simpa only [hEven, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f).symm
  change (∫ t in (-1 : ℝ)..1, f t) / 2 = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hneg hpos, hs]
  rw [← two_mul, mul_comm, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact orientation_moment_eq_sum hp hgap r n

/-- The replay term with denominator power `4 + L`, including the volume prefactor. -/
theorem paired_orientation_replay_term {a b c : ℝ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c)
    (r L : ℕ) (hr : r ≤ 3 + L) :
    let γ := (a + c) / 2
    let h := (a - b) / 2
    let k := (c - b) / 2
    let d := (γ - h) * (γ - k)
    let p := h * k
    let n := 3 + L - r
    (Real.pi ^ 13 * Real.sqrt Real.pi / (γ ^ 4 * Real.sqrt γ)) *
      (∫ t in (0 : ℝ)..1, t ^ (2 * r) /
        ((d - p * t ^ 2) ^ (4 + L) * Real.sqrt (d - p * t ^ 2))) =
      (gaussianCommonScale b / (γ ^ 5 * d ^ (n + 1))) *
        ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * p ^ j /
          ((2 * (r + j) + 1 : ℕ) * (γ * b) ^ (r + j)) := by
  let γ := (a + c) / 2
  let h := (a - b) / 2
  let k := (c - b) / 2
  let d := (γ - h) * (γ - k)
  let p := h * k
  let n := 3 + L - r
  let S := ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) * p ^ j /
    ((2 * (r + j) + 1 : ℕ) * (γ * b) ^ (r + j))
  change (Real.pi ^ 13 * Real.sqrt Real.pi / (γ ^ 4 * Real.sqrt γ)) *
    (∫ t in (0 : ℝ)..1, t ^ (2 * r) /
      ((d - p * t ^ 2) ^ (4 + L) * Real.sqrt (d - p * t ^ 2))) =
    (gaussianCommonScale b / (γ ^ 5 * d ^ (n + 1))) * S
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hp : 0 ≤ p :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hba) (by norm_num))
      (div_nonneg (sub_nonneg.mpr hbc) (by norm_num))
  have he : d - p = γ * b := aligned_determinant_factor a b c
  have hgap : 0 < d - p := he ▸ mul_pos hγ hb
  have hd : 0 < d := by linarith
  have hexp : r + n + 1 = 4 + L := by dsimp [n]; omega
  rw [← hexp, orientation_moment_eq_sum hp hgap, he]
  change (Real.pi ^ 13 * Real.sqrt Real.pi / (γ ^ 4 * Real.sqrt γ)) *
    (S / (d ^ (n + 1) * Real.sqrt (γ * b))) =
    (gaussianCommonScale b / (γ ^ 5 * d ^ (n + 1))) * S
  conv_rhs => rw [div_mul_eq_div_div, ← gaussian_endpoint_scale hγ hb]
  have h₁ : Real.sqrt γ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hγ)
  have h₂ : Real.sqrt (γ * b) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (mul_pos hγ hb))
  field_simp [h₁, h₂, ne_of_gt hγ, ne_of_gt hd]

/-- Exact rational orientation coefficient after removing the common Gaussian scale.
The extra exponent `q` is the inverse-invariant power of the replay term. -/
def rationalOrientation (a b c : ℚ) (r L q : ℕ) : ℚ :=
  let γ := (a + c) / 2
  let h := (a - b) / 2
  let k := (c - b) / 2
  let d := (γ - h) * (γ - k)
  let n := 3 + L - r
  (∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℚ) * (h * k) ^ j /
    ((2 * (r + j) + 1 : ℕ) * (γ * b) ^ (r + j))) / (γ ^ (5 + q) * d ^ (n + 1))

/-- Interpret the replay coefficient as the analytic orientation term at rational widths. -/
theorem paired_orientation_rational_replay {a b c : ℚ}
    (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (r L q : ℕ) (hr : r ≤ 3 + L) :
    let γ : ℝ := ((a : ℝ) + (c : ℝ)) / 2
    let h : ℝ := ((a : ℝ) - (b : ℝ)) / 2
    let k : ℝ := ((c : ℝ) - (b : ℝ)) / 2
    let d := (γ - h) * (γ - k)
    let p := h * k
    ((Real.pi ^ 13 * Real.sqrt Real.pi / (γ ^ 4 * Real.sqrt γ)) *
      (∫ t in (0 : ℝ)..1, t ^ (2 * r) /
        ((d - p * t ^ 2) ^ (4 + L) * Real.sqrt (d - p * t ^ 2)))) / γ ^ q =
      gaussianCommonScale (b : ℝ) * (rationalOrientation a b c r L q : ℝ) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have ha' : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  have hc' : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc
  have hterm := paired_orientation_replay_term hb' ha' hc' r L hr
  dsimp only at hterm ⊢
  rw [hterm]
  unfold rationalOrientation
  dsimp only
  push_cast
  rw [pow_add _ 5 q]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Squared radius in the perpendicular plane has constant density on the positive half-line. -/
theorem planar_squared_radius_map :
    Measure.map (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) volume =
      ENNReal.ofReal Real.pi • volume.restrict (Ici (0 : ℝ)) := by
  let μ : Measure ℝ := Measure.map (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) volume
  let ν : Measure ℝ := ENNReal.ofReal Real.pi • volume.restrict (Ici (0 : ℝ))
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  have hμ (t : ℝ) : μ (Iic t) = ENNReal.ofReal Real.pi * ENNReal.ofReal t := by
    rw [show μ = Measure.map (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) volume from rfl,
      Measure.map_apply hm measurableSet_Iic]
    by_cases ht : 0 ≤ t
    · have hball : (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) ⁻¹' Iic t =
          Metric.closedBall 0 (Real.sqrt t) := by
        ext x
        change ‖x‖ ^ 2 ≤ t ↔ dist x 0 ≤ Real.sqrt t
        rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg t), Real.sq_sqrt ht]
      rw [hball, EuclideanSpace.volume_closedBall_fin_two,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg t), Real.sq_sqrt ht, mul_comm]
    · have hempty : (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2) ⁻¹' Iic t = ∅ := by
        exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ht ((sq_nonneg ‖x‖).trans hx))
      rw [hempty, measure_empty, ENNReal.ofReal_eq_zero.mpr (le_of_not_ge ht), mul_zero]
  have hν (t : ℝ) : ν (Iic t) = ENNReal.ofReal Real.pi * ENNReal.ofReal t := by
    simp only [ν, Measure.smul_apply, Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Ici, Real.volume_Icc, sub_zero, smul_eq_mul]
  have hagree (t : ℝ) : μ (Iic t) = ν (Iic t) := (hμ t).trans (hν t).symm
  have hfinite (t : ℝ) : μ (Iic t) ≠ ⊤ := by
    rw [hμ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hνfinite (t : ℝ) : ν (Iic t) ≠ ⊤ := hagree t ▸ hfinite t
  change μ = ν
  refine Measure.ext_of_Ioc' μ ν (fun _ b _ => ?_) (fun a b hab => ?_)
  · exact (lt_of_le_of_lt (measure_mono Ioc_subset_Iic_self) (lt_top_iff_ne_top.mpr (hfinite b))).ne
  · rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic (hfinite a),
      measure_sdiff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic (hνfinite a),
      hagree a, hagree b]

#print axioms orientation_moment_eq_sum
#print axioms uniform_orientation_moment_eq_sum
#print axioms paired_orientation_replay_term
#print axioms paired_orientation_rational_replay
#print axioms planar_squared_radius_map

end FCP.BFSSFixed52OrientationMoment
