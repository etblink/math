import BFSSFixed52OrientationMoment
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace FCP.BFSSFixed52SphereLaw
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Pointwise
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Split := WithLp 2 (Plane × ℝ)

private def region (s : Set ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ioo 0 1 ∧ x.2 ^ 2 ≤ x.1 ∧ x.2 / Real.sqrt x.1 ∈ s}

private theorem region_meas {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (region s) :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurableSet_le (measurable_snd.pow_const 2) measurable_fst).inter
      ((measurable_snd.div measurable_fst.sqrt) hs))

private def weight (w : ℝ) := (Ioo (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal √u) w

private theorem region_volume {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.prod volume) (region s) =
      (∫⁻ w, weight w) * volume (s ∩ Icc (-1) 1) := by
  rw [Measure.prod_apply (region_meas hs), ← lintegral_mul_const _
    (show Measurable weight from Measurable.indicator (by fun_prop) measurableSet_Ioo)]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ Ioo (0 : ℝ) 1
  · have h := Real.sqrt_pos.mpr hw.1
    have he : Prod.mk w ⁻¹' region s =
        (fun z => (√w)⁻¹ * z) ⁻¹' (s ∩ Icc (-1) 1) := by
      ext z
      simp only [region, mem_preimage, mem_ofPred_eq, hw, true_and, mem_inter_iff, mem_Icc,
        inv_mul_eq_div, le_div_iff₀ h, div_le_iff₀ h, neg_one_mul, one_mul]
      have he' : z ^ 2 ≤ w ↔ -√w ≤ z ∧ z ≤ √w := by
        rw [← abs_le, ← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff hw.1.le]
      rw [he', and_comm]
    rw [he, Real.volume_preimage_mul_left (inv_ne_zero h.ne'), inv_inv, abs_of_pos h,
      weight, indicator_of_mem hw]
  · have he : Prod.mk w ⁻¹' region s = ∅ := eq_empty_of_forall_notMem fun _ hx => hw hx.1
    rw [he, measure_empty, weight, indicator_of_notMem hw, zero_mul]

private def cyl (x : Plane × ℝ) : ℝ × ℝ := (‖x.1‖ ^ 2 + x.2 ^ 2, x.2)

private theorem cyl_meas : Measurable cyl := by unfold cyl; fun_prop

private theorem cyl_volume {s : Set ℝ} (hs : MeasurableSet s) :
    volume (cyl ⁻¹' region s) = ENNReal.ofReal Real.pi * (volume.prod volume) (region s) := by
  have hm := region_meas hs
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (cyl_meas hm),
    Measure.prod_apply_symm hm, ← lintegral_const_mul _ (measurable_measure_prodMk_right hm)]
  apply lintegral_congr
  intro z
  let T := (fun w : ℝ => (w, z)) ⁻¹' region s
  have ht : MeasurableSet T := measurable_prodMk_right hm
  let U := (fun w => w + z ^ 2) ⁻¹' T
  have hu : MeasurableSet U := (measurable_id.add_const _) ht
  have hsub : U ⊆ Ici (0 : ℝ) := by
    intro w hw
    have h : z ^ 2 ≤ w + z ^ 2 := hw.2.1
    exact le_of_add_le_add_right (by simpa using h : 0 + z ^ 2 ≤ w + z ^ 2)
  change volume ((fun x : Plane => ‖x‖ ^ 2) ⁻¹' U) = _ * volume T
  rw [← Measure.map_apply (show Measurable (fun x : Plane => ‖x‖ ^ 2) by fun_prop) hu,
    FCP.BFSSFixed52OrientationMoment.planar_squared_radius_map, Measure.smul_apply,
    Measure.restrict_apply hu, inter_eq_left.mpr hsub]
  exact congrArg (ENNReal.ofReal Real.pi * ·)
    ((measurePreserving_add_right volume (z ^ 2)).measure_preimage ht.nullMeasurableSet)

abbrev Axis := sphere (0 : Space) 1
def area : Measure Axis := (volume : Measure Space).toSphere
def law : Measure Axis := (area univ)⁻¹ • area

private theorem split_axis (a : Axis) :
    ∃ e : Space ≃ₗᵢ[ℝ] Split, e a = WithLp.toLp 2 ((0 : Plane), (1 : ℝ)) := by
  have hd : Module.finrank ℝ Split = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (Plane × ℝ)).finrank_eq, Module.finrank_prod]
    simp [Plane]
  let e : Space ≃ₗᵢ[ℝ] Split :=
    ((stdOrthonormalBasis ℝ Split).reindex (finCongr hd)).repr.symm
  let v : Split := WithLp.toLp 2 (0, 1)
  have hv : ‖v‖ = 1 := by
    have h : ‖v‖ ^ 2 = 1 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [v]
    nlinarith [norm_nonneg v]
  refine ⟨e.trans (Submodule.reflection (ℝ ∙ (e a - v))ᗮ), Submodule.reflection_sub ?_⟩
  rw [e.norm_map, hv, mem_sphere_zero_iff_norm.mp a.property]

def dot (a b : Axis) := ⟪(a : Space), (b : Space)⟫

private def cone (a : Axis) (s : Set ℝ) : Set Space :=
  {x | ‖x‖ ^ 2 ∈ Ioo (0 : ℝ) 1 ∧ ⟪(a : Space), x⟫ / ‖x‖ ∈ s}

private theorem sphere_cone (a : Axis) (s : Set ℝ) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (dot a ⁻¹' s)) = cone a s := by
  ext x
  rw [mem_smul]
  constructor
  · rintro ⟨r, hr, _, ⟨b, hb, rfl⟩, rfl⟩
    have h : ‖r • (b : Space)‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp b.property, mul_one, Real.norm_eq_abs,
        abs_of_pos hr.1]
    unfold cone
    rw [mem_ofPred_eq, h, real_inner_smul_right, mul_div_cancel_left₀ _ hr.1.ne']
    exact ⟨⟨pow_pos hr.1 _, by nlinarith [hr.1, hr.2]⟩, hb⟩
  · rintro ⟨⟨hp, hu⟩, hs⟩
    have hx : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
    let b : Axis := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne'])⟩
    refine ⟨‖x‖, ⟨hx, by nlinarith⟩, b, ⟨b, ?_, rfl⟩, smul_inv_smul₀ hx.ne' x⟩
    change ⟪(a : Space), ‖x‖⁻¹ • x⟫ ∈ s
    rwa [real_inner_smul_right, inv_mul_eq_div]

private theorem cone_volume (a : Axis) {s : Set ℝ} (hs : MeasurableSet s) :
    volume (cone a s) = volume (cyl ⁻¹' region s) := by
  obtain ⟨e, he⟩ := split_axis a
  have hm : MeasurableSet (cone a s) :=
    (show Measurable (fun x : Space => ‖x‖ ^ 2) by fun_prop) measurableSet_Ioo |>.inter
      ((show Measurable (fun x : Space => ⟪(a : Space), x⟫ / ‖x‖) by fun_prop) hs)
  rw [← e.symm.measurePreserving.measure_preimage
    hm.nullMeasurableSet, ← (WithLp.volume_preserving_toLp Plane ℝ).measure_preimage (e.symm.continuous.measurable hm).nullMeasurableSet]
  congr 1
  ext ⟨x, z⟩
  let y : Split := WithLp.toLp 2 (x, z)
  have hi : ⟪(a : Space), e.symm y⟫ = z := by
    rw [← e.inner_map_map, he, e.apply_symm_apply, WithLp.prod_inner_apply]
    simp [y]
  have hn : ‖y‖ ^ 2 = ‖x‖ ^ 2 + z ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [y, Real.norm_eq_abs]
  change (‖e.symm y‖ ^ 2 ∈ Ioo (0 : ℝ) 1 ∧ ⟪(a : Space), e.symm y⟫ / ‖e.symm y‖ ∈ s) ↔
    (‖x‖ ^ 2 + z ^ 2 ∈ Ioo (0 : ℝ) 1 ∧ z ^ 2 ≤ ‖x‖ ^ 2 + z ^ 2 ∧ z / √(‖x‖ ^ 2 + z ^ 2) ∈ s)
  rw [hi, e.symm.norm_map, ← hn, Real.sqrt_sq (norm_nonneg y),
    and_iff_right (show z ^ 2 ≤ ‖y‖ ^ 2 by rw [hn]; nlinarith)]

instance : IsProbabilityMeasure law where
  measure_univ := by
    have hn : area univ ≠ 0 := fun h =>
      Measure.toSphere_ne_zero (volume : Measure Space) (Measure.measure_univ_eq_zero.mp h)
    rw [law, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hn
      (by unfold area; exact measure_ne_top _ _)]

private theorem dot_meas (a : Axis) : Measurable (dot a) := by unfold dot; fun_prop

theorem axis_map (a : Axis) :
    Measure.map (dot a) law = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1) 1) := by
  let C := (area univ)⁻¹ * (Module.finrank ℝ Space : ℝ≥0∞) *
    ENNReal.ofReal Real.pi * (∫⁻ w, weight w)
  have factor (s : Set ℝ) (hs : MeasurableSet s) :
      law (dot a ⁻¹' s) = C * volume (s ∩ Icc (-1) 1) := by
    rw [law, Measure.smul_apply, smul_eq_mul, area, Measure.toSphere_apply' _ (dot_meas a hs),
      sphere_cone, cone_volume a hs, cyl_volume hs, region_volume hs]
    simp only [C, area, mul_assoc]
  have h := factor univ MeasurableSet.univ
  rw [preimage_univ, measure_univ, univ_inter, Real.volume_Icc] at h
  norm_num at h
  have hc : C = (2 : ℝ≥0∞)⁻¹ := by
    rw [← one_mul ((2 : ℝ≥0∞)⁻¹), h, ENNReal.mul_inv_cancel_right (by norm_num) (by norm_num)]
  ext s hs
  rw [Measure.map_apply (dot_meas a) hs, factor s hs, hc, Measure.smul_apply,
    Measure.restrict_apply hs, smul_eq_mul]

theorem pair_map :
    Measure.map (Function.uncurry dot) (law.prod law) =
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1) 1) := by
  have hm : Measurable (Function.uncurry dot) := by unfold Function.uncurry dot; fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have h (a : Axis) : law (Prod.mk a ⁻¹' (Function.uncurry dot ⁻¹' s)) =
      ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1) 1)) s := by
    rw [← axis_map a, Measure.map_apply (dot_meas a) hs]
    rfl
  simp_rw [h]
  simp

theorem pair_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f (dot x.1 x.2) ∂law.prod law) = (∫ t in (-1 : ℝ)..1, f t) / 2 := by
  have hm : Measurable (Function.uncurry dot) := by unfold Function.uncurry dot; fun_prop
  change (∫ x, f (Function.uncurry dot x) ∂law.prod law) = _
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, pair_map, integral_smul_measure,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Icc_eq_integral_Ioc]
  simp [div_eq_inv_mul]

open FCP.BFSSFixed52OrientationMoment FCP.BFSSFixed52ScalarMargin

theorem sphere_rational_replay {a b c : ℚ}
    (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (r L q : ℕ) (hr : r ≤ 3 + L) :
    let γ : ℝ := ((a : ℝ) + (c : ℝ)) / 2
    let h : ℝ := ((a : ℝ) - (b : ℝ)) / 2
    let k : ℝ := ((c : ℝ) - (b : ℝ)) / 2
    let d := (γ - h) * (γ - k)
    let p := h * k
    let f := fun t : ℝ => t ^ (2 * r) /
        ((d - p * t ^ 2) ^ (4 + L) * Real.sqrt (d - p * t ^ 2))
    ((Real.pi ^ 13 * Real.sqrt Real.pi / (γ ^ 4 * Real.sqrt γ)) *
      (∫ x, f (dot x.1 x.2) ∂law.prod law)) / γ ^ q =
      gaussianCommonScale (b : ℝ) * (rationalOrientation a b c r L q : ℝ) := by
  intro γ h k d p f
  have hp : 0 ≤ p := mul_nonneg
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hba)) (by norm_num))
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hbc)) (by norm_num))
  have hd : 0 < d - p := by
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    have ha : (b : ℝ) ≤ a := by exact_mod_cast hba
    have hc : (b : ℝ) ≤ c := by exact_mod_cast hbc
    rw [show d - p = γ * b from aligned_determinant_factor a b c]
    exact mul_pos (by unfold γ; linarith) hb'
  have ht : (∫ x, f (dot x.1 x.2) ∂law.prod law) = ∫ t in (0 : ℝ)..1, f t := by
    rw [pair_integral (f := f) (by unfold f; fun_prop)]
    unfold f
    rw [show 4 + L = r + (3 + L - r) + 1 by omega,
      uniform_orientation_moment_eq_sum hp hd, orientation_moment_eq_sum hp hd]
  rw [ht]
  exact paired_orientation_rational_replay hb hba hbc r L q hr

#print axioms axis_map
#print axioms pair_map
#print axioms pair_integral
#print axioms sphere_rational_replay
end FCP.BFSSFixed52SphereLaw
