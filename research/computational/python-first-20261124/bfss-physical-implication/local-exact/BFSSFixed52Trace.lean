import BFSSFixed52GramSphere
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace FCP.BFSSFixed52Trace
open MeasureTheory Real Matrix Metric
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments FCP.BFSSFixed52OrientationMoment FCP.BFSSFixed52ScalarMargin
open scoped Matrix

theorem inverse_trace {γ h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hg : h+k < γ) (n m : Axis) :
    let D := (γ-h)*(γ-k)-h*k*(dot n m)^2
    Matrix.trace ((precision γ h k n m)⁻¹) = 1/γ + (2*γ-h-k)/D := by
  intro D
  have hp := precision_pos hh hk hg n m
  have hγ : 0 < γ := by linarith
  have hd : 0 < D := pos_of_mul_pos_right ((precision_det hγ h k n m) ▸ hp.det_pos) hγ.le
  have hn : ∑ i, n.val i ^ 2 = 1 := by
    have H := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) n.val
    rw [mem_sphere_zero_iff_norm.mp n.property] at H
    simpa [Real.norm_eq_abs] using H.symm
  have hm : ∑ i, m.val i ^ 2 = 1 := by
    have H := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) m.val
    rw [mem_sphere_zero_iff_norm.mp m.property] at H
    simpa [Real.norm_eq_abs] using H.symm
  simp only [Fin.sum_univ_three] at hn hm
  rw [Matrix.inv_def, Matrix.trace_smul, Matrix.adjugate_fin_three]
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul, Ring.inverse_eq_inv]
  rw [precision_det hγ]
  dsimp [D, dot, PiLp.inner_apply] at hd ⊢
  simp only [conj_trivial, Fin.sum_univ_three, precision, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  norm_num
  simp only [conj_trivial, Fin.sum_univ_three] at hd
  field_simp [hγ.ne', hd.ne']
  have h1 := congrArg (fun t : ℝ => γ*h*t) hn
  have h2 := congrArg (fun t : ℝ => γ*k*t) hm
  have h3 := congrArg (fun t : ℝ => h*k*t*((m.val 0)^2+(m.val 1)^2+(m.val 2)^2)) hn
  have h4 := congrArg (fun t : ℝ => h*k*t) hm
  nlinarith [h1,h2,h3,h4]

theorem trace_orientation {a b c : ℚ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) :
    let γ : ℝ := ((a : ℝ) + (c : ℝ))/2
    let h : ℝ := ((a : ℝ) - (b : ℝ))/2
    let k : ℝ := ((c : ℝ) - (b : ℝ))/2
    let d := (γ-h)*(γ-k)
    let p := h*k
    let D := fun z : Axis × Axis => d-p*(dot z.1 z.2)^2
    let C := π ^ 13 * √π / (γ^4 * √γ)
    (∫ z, C * ((1/γ)/(D z^4*√(D z)) + (2*γ-h-k)/(D z^5*√(D z))) ∂law.prod law) =
      gaussianCommonScale b * ((rationalOrientation a b c 0 0 1 : ℝ) +
        (2*γ-h-k)*(rationalOrientation a b c 0 1 0 : ℝ)) := by
  intro γ h k d p D C
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have ha' : (b : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (b : ℝ) ≤ c := by exact_mod_cast hc
  have hg : 0 < γ := by unfold γ; linarith
  have hpos (z : Axis × Axis) : 0 < D z := by
    have H := (precision_pos (show 0 ≤ h by unfold h; linarith)
      (show 0 ≤ k by unfold k; linarith) (show h+k < γ by unfold h k γ; linarith) z.1 z.2).det_pos
    rw [precision_det hg] at H
    exact pos_of_mul_pos_right H hg.le
  let f : Axis × Axis → ℝ := fun z => 1 / (D z ^ 4 * √(D z))
  let g : Axis × Axis → ℝ := fun z => 1 / (D z ^ 5 * √(D z))
  have hf : Continuous f := by
    apply Continuous.div continuous_const
    · unfold D dot
      fun_prop
    · intro z
      exact mul_ne_zero (pow_ne_zero _ (hpos z).ne') (Real.sqrt_pos.mpr (hpos z)).ne'
  have hg' : Continuous g := by
    apply Continuous.div continuous_const
    · unfold D dot
      fun_prop
    · intro z
      exact mul_ne_zero (pow_ne_zero _ (hpos z).ne') (Real.sqrt_pos.mpr (hpos z)).ne'
  have fi : Integrable f (law.prod law) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have gi : Integrable g (law.prod law) := hg'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H0 := sphere_rational_replay hb ha hc 0 0 1 (by decide)
  have H1 := sphere_rational_replay hb ha hc 0 1 0 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, pow_zero, pow_one, Nat.reduceAdd] at H0 H1
  change C * (∫ z, f z ∂law.prod law) / γ = _ at H0
  change C * (∫ z, g z ∂law.prod law) / γ ^ 0 = _ at H1
  simp only [pow_zero, div_one] at H1
  have he : (fun z => C * ((1/γ)/(D z^4*√(D z)) + (2*γ-h-k)/(D z^5*√(D z)))) =
      (fun z => (C/γ) * f z + (C*(2*γ-h-k)) * g z) := by
    ext z
    dsimp [f,g]
    ring
  rw [he, integral_add (fi.const_mul _) (gi.const_mul _), integral_const_mul, integral_const_mul]
  rw [mul_add, ← H0]
  rw [show gaussianCommonScale (b : ℝ) * ((2*γ-h-k) * (rationalOrientation a b c 0 1 0 : ℝ)) = (2*γ-h-k) * (gaussianCommonScale (b : ℝ) * (rationalOrientation a b c 0 1 0 : ℝ)) by ring, ← H1]
  ring

theorem trace_gaussian {a b c : ℚ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) :
    let γ : ℝ := ((a : ℝ) + (c : ℝ))/2
    let h : ℝ := ((a : ℝ) - (b : ℝ))/2
    let k : ℝ := ((c : ℝ) - (b : ℝ))/2
    (∫ z : Axis × Axis, ((precision γ h k z.1 z.2)⁻¹).trace *
      ((√π)^27 / (√(precision γ h k z.1 z.2).det)^9) ∂law.prod law) =
      gaussianCommonScale b * ((rationalOrientation a b c 0 0 1 : ℝ) +
        (2*γ-h-k)*(rationalOrientation a b c 0 1 0 : ℝ)) := by
  intro γ h k
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have ha' : (b : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (b : ℝ) ≤ c := by exact_mod_cast hc
  have hh : 0 ≤ h := by unfold h; linarith
  have hk : 0 ≤ k := by unfold k; linarith
  have hg : h+k < γ := by unfold h k γ; linarith
  have H := trace_orientation hb ha hc
  change (∫ z : Axis × Axis, _ ∂law.prod law) = _ at H
  rw [← H]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  let D := (γ-h)*(γ-k)-h*k*(dot z.1 z.2)^2
  let C := π^13 * √π / (γ^4 * √γ)
  have hp := precision_pos hh hk hg z.1 z.2
  have hd : 0 < D := by
    have he := precision_det (show 0 < γ by linarith [hh,hk,hg]) h k z.1 z.2
    exact pos_of_mul_pos_right (he ▸ hp.det_pos) (by linarith [hh,hk,hg])
  have hn : (√π)^27 / (√(precision γ h k z.1 z.2).det)^9 = C / (D^4 * √D) := by
    have he := profile_volume hb' ha' hc' z.1 z.2
    simp_rw [profile_pair] at he
    rw [gaussian_volume hp] at he
    simpa only [C, D, γ, h, k, div_eq_mul_inv, one_mul] using he
  dsimp only
  rw [inverse_trace hh hk hg z.1 z.2, hn]
  change (1/γ + (2*γ-h-k)/D) * (C / (D^4 * √D)) = C * ((1/γ)/(D^4*√D) + (2*γ-h-k)/(D^5*√D))
  field_simp [hd.ne', (Real.sqrt_pos.mpr hd).ne']

#print axioms inverse_trace
#print axioms trace_orientation
#print axioms trace_gaussian
end FCP.BFSSFixed52Trace
