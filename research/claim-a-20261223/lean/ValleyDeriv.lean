import ValleyTrial

/-! LOCAL CANDIDATE, not qualified. First derivatives of the trial functions, with their leading terms. -/
set_option autoImplicit false

namespace FCP.ValleyTrial
noncomputable section
open Complex Filter Topology FCP.ValleyAlgebra

/-- The line through `x` in a coordinate direction. -/
def ray (x : P) (i : Fin 9) (A : Fin 3) (t : ℝ) : P := x + t • EuclideanSpace.single (i, A) (1 : ℝ)

theorem ray_zero (x : P) (i : Fin 9) (A : Fin 3) : ray x i A 0 = x := by unfold ray; rw [zero_smul, add_zero]

/-- The coordinate direction, as nine colour vectors. -/
def dir (i : Fin 9) (A : Fin 3) (j : Fin 9) (B : Fin 3) : ℝ := if j = i ∧ B = A then 1 else 0

theorem co_ray (x : P) (i : Fin 9) (A : Fin 3) (t : ℝ) (j : Fin 9) (B : Fin 3) : co (ray x i A t) j B = co x j B + t * dir i A j B := by
  unfold co ray dir
  change x (j, B) + t * (EuclideanSpace.single (i, A) (1 : ℝ) : P) (j, B) = _
  rw [PiLp.single_apply]
  congr 2
  by_cases h : j = i ∧ B = A
  · rw [ite_eq_left h, ite_eq_left (Prod.ext h.1 h.2)]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩]

variable (x : P) (i : Fin 9) (A : Fin 3)

theorem co_deriv (j : Fin 9) (B : Fin 3) : HasDerivAt (fun t => co (ray x i A t) j B) (dir i A j B) 0 := by
  simp only [co_ray]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dir i A j B)).const_add (co x j B)

theorem pp_deriv : HasDerivAt (fun t => pp (ray x i A t)) (if i = 1 then 2 * co x 1 A else 0) 0 := by
  have h : HasDerivAt (fun t => pp (ray x i A t)) (∑ B, 2 * co x 1 B * dir i A 1 B) 0 := by
    unfold pp
    refine HasDerivAt.fun_sum fun B _ => ?_
    have h1 := (co_deriv x i A 1 B).pow 2
    rw [ray_zero] at h1
    refine h1.congr_deriv ?_
    push_cast; ring
  refine h.congr_deriv ?_
  unfold dir
  by_cases hi : i = 1
  · subst hi; simp
  · simp [hi, Ne.symm hi]

theorem zz_deriv : HasDerivAt (fun t => zz (ray x i A t)) (if i = 1 then 0 else 2 * co x i A) 0 := by
  have h : HasDerivAt (fun t => zz (ray x i A t)) (∑ j, ∑ B, if j = 1 then 0 else 2 * co x j B * dir i A j B) 0 := by
    unfold zz
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun B _ => ?_
    by_cases hj : j = 1
    · simp only [ite_eq_left hj]; exact hasDerivAt_const _ _
    · simp only [ite_eq_right hj]
      have h1 := (co_deriv x i A j B).pow 2
      rw [ray_zero] at h1
      refine h1.congr_deriv ?_
      push_cast; ring
  refine h.congr_deriv ?_
  rw [Finset.sum_eq_single i]
  · by_cases hi : i = 1
    · simp [hi]
    · simp only [ite_eq_right hi]; unfold dir; simp
  · intro j _ hj; refine Finset.sum_eq_zero fun B _ => ?_
    unfold dir; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cr_deriv (j : Fin 9) (C : Fin 3) : HasDerivAt (fun t => cr (co (ray x i A t) 1) (co (ray x i A t) j) C) (cr (dir i A 1) (co x j) C + cr (co x 1) (dir i A j) C) 0 := by
  have h := fun j B => co_deriv x i A j B
  have e : ∀ j B, co (ray x i A 0) j B = co x j B := fun j B => by rw [ray_zero]
  fin_cases C
  · refine (((h 1 1).mul (h j 2)).sub ((h 1 2).mul (h j 1))).congr_deriv ?_
    simp only [e]; change _ = dir i A 1 1 * co x j 2 - dir i A 1 2 * co x j 1 + (co x 1 1 * dir i A j 2 - co x 1 2 * dir i A j 1); ring
  · refine (((h 1 2).mul (h j 0)).sub ((h 1 0).mul (h j 2))).congr_deriv ?_
    simp only [e]; change _ = dir i A 1 2 * co x j 0 - dir i A 1 0 * co x j 2 + (co x 1 2 * dir i A j 0 - co x 1 0 * dir i A j 2); ring
  · refine (((h 1 0).mul (h j 1)).sub ((h 1 1).mul (h j 0))).congr_deriv ?_
    simp only [e]; change _ = dir i A 1 0 * co x j 1 - dir i A 1 1 * co x j 0 + (co x 1 0 * dir i A j 1 - co x 1 1 * dir i A j 0); ring

/-- Derivative of the energy `Σ |x_1 × x_j|²`. -/
def dcc : ℝ := ∑ j, ∑ C, 2 * cr (co x 1) (co x j) C * (cr (dir i A 1) (co x j) C + cr (co x 1) (dir i A j) C)

theorem cc_deriv : HasDerivAt (fun t => cc (ray x i A t)) (dcc x i A) 0 := by
  unfold cc dcc
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun C _ => ?_
  have h1 := (cr_deriv x i A j C).pow 2
  rw [ray_zero] at h1
  refine h1.congr_deriv ?_
  push_cast; ring

theorem dcc_transverse (hi : i ≠ 1) : dcc x i A = -2 * cr (co x 1) (cr (co x 1) (co x i)) A := by
  unfold dcc
  have h1 : dir i A 1 = fun _ => 0 := by funext B; unfold dir; simp [Ne.symm hi]
  rw [Finset.sum_eq_single i]
  · have h2 : dir i A i = fun B => if B = A then 1 else 0 := by funext B; unfold dir; simp
    rw [h1, h2, Fin.sum_univ_three]
    fin_cases A <;> simp [cr] <;> ring
  · intro j _ hj
    have h2 : dir i A j = fun _ => 0 := by funext B; unfold dir; simp [hj]
    refine Finset.sum_eq_zero fun C _ => ?_
    rw [h1, h2]
    fin_cases C <;> simp [cr]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem rad_ray (h : 1 < pp x) : HasDerivAt (fun t => rad (pp (ray x i A t))) (if i = 1 then co x 1 A / Real.sqrt (pp x) else 0) 0 := by
  have h1 := rad_deriv h
  have h2 : HasDerivAt rad (1 / (2 * Real.sqrt (pp x))) (pp (ray x i A 0)) := by rw [ray_zero]; exact h1
  refine (h2.comp (0 : ℝ) (pp_deriv x i A)).congr_deriv ?_
  split_ifs
  · field_simp
  · rw [mul_zero]

/-- Derivative of the Gaussian exponent. -/
def dgg : ℝ := dcc x i A / (Real.sqrt 2 * Real.sqrt (pp x)) - if i = 1 then gg x * co x 1 A / pp x else 0

theorem gg_ray (h : 1 < pp x) : HasDerivAt (fun t => gg (ray x i A t)) (dgg x i A) 0 := by
  have hs : 0 < Real.sqrt (pp x) := Real.sqrt_pos.mpr (by linarith)
  have hq : Real.sqrt (pp x) * Real.sqrt (pp x) = pp x := Real.mul_self_sqrt (by linarith)
  have h1 := (cc_deriv x i A).div ((rad_ray x i A h).const_mul (Real.sqrt 2)) (by rw [ray_zero]; exact (mul_pos (by positivity) (rad_pos _)).ne')
  refine h1.congr_deriv ?_
  unfold dgg gg
  rw [ray_zero, rad_eq h.le]
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  split_ifs
  · rw [← hq]; field_simp; rw [Real.sqrt_sq hs.le]
  · rw [mul_zero, mul_zero, sub_zero, sub_zero]; field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The part of the amplitude without the cut-off. -/
def wave (k : ℝ) (x : P) : ℂ := Complex.exp (I * ((k * rad (pp x) : ℝ) : ℂ) - ((gg x : ℝ) : ℂ))

theorem wave_norm (k : ℝ) (x : P) : ‖wave k x‖ = Real.exp (-gg x) := by
  unfold wave; rw [Complex.norm_exp]; congr 1; simp

theorem amp_eq (n k : ℝ) (x : P) : amp n k x = wave k x * ((cut (zz x / n ^ 2) : ℝ) : ℂ) := rfl

theorem wave_ray (k : ℝ) (h : 1 < pp x) : HasDerivAt (fun t => wave k (ray x i A t)) ((I * ((if i = 1 then k * (co x 1 A / Real.sqrt (pp x)) else 0 : ℝ) : ℂ) - (dgg x i A : ℂ)) * wave k x) 0 := by
  have h1 : HasDerivAt (fun t => ((k * rad (pp (ray x i A t)) : ℝ) : ℂ)) ((if i = 1 then k * (co x 1 A / Real.sqrt (pp x)) else 0 : ℝ) : ℂ) 0 :=
    (((rad_ray x i A h).const_mul k).congr_deriv (by split_ifs <;> simp)).ofReal_comp
  have h2 : HasDerivAt (fun t => ((gg (ray x i A t) : ℝ) : ℂ)) ((dgg x i A : ℝ) : ℂ) 0 := (gg_ray x i A h).ofReal_comp
  refine (((h1.const_mul I).sub h2).cexp).congr_deriv ?_
  unfold wave
  simp only [Pi.sub_apply]
  rw [ray_zero, mul_comm]

variable {x} in
/-- **Derivative of a trial function.** -/
theorem trial_ray {n k : ℝ} {Φ : (Fin 3 → ℝ) → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (h : 1 < pp x) :
    HasDerivAt (fun t => trial n k Φ (ray x i A t)) ((I * ((if i = 1 then k * (co x 1 A / Real.sqrt (pp x)) else 0 : ℝ) : ℂ) - (dgg x i A : ℂ)) • trial n k Φ x +
      ((wave k x * ((deriv cut (zz x / n ^ 2) * ((if i = 1 then 0 else 2 * co x i A) / n ^ 2) : ℝ) : ℂ)) • Φ (val n x) +
        amp n k x • fderiv ℝ Φ (val n x) (fun B => (n ^ 4)⁻¹ * dir i A 1 B))) 0 := by
  have hc : HasDerivAt cut (deriv cut (zz (ray x i A 0) / n ^ 2)) (zz (ray x i A 0) / n ^ 2) := ((cut_contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun t => ((cut (zz (ray x i A t) / n ^ 2) : ℝ) : ℂ)) ((deriv cut (zz x / n ^ 2) * ((if i = 1 then 0 else 2 * co x i A) / n ^ 2) : ℝ) : ℂ) 0 := by
    have h2 := (hc.comp (0 : ℝ) ((zz_deriv x i A).div_const (n ^ 2))).ofReal_comp
    rw [ray_zero] at h2
    exact h2
  have h3 : HasDerivAt (fun t => val n (ray x i A t)) (fun B => (n ^ 4)⁻¹ * dir i A 1 B) 0 := hasDerivAt_pi.mpr fun B => (co_deriv x i A 1 B).const_mul _
  have h4 : HasDerivAt (fun t => Φ (val n (ray x i A t))) (fderiv ℝ Φ (val n x) (fun B => (n ^ 4)⁻¹ * dir i A 1 B)) 0 := by
    have h5 : HasFDerivAt Φ (fderiv ℝ Φ (val n (ray x i A 0))) (val n (ray x i A 0)) := (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h6 := h5.comp_hasDerivAt (0 : ℝ) h3
    rw [ray_zero] at h6; exact h6
  have h7 := ((wave_ray x i A k h).mul h1).smul h4
  refine h7.congr_deriv ?_
  unfold trial
  simp only [Pi.mul_apply]
  rw [amp_eq, ray_zero]
  module

theorem fderiv_ray {f : P → E} (hf : DifferentiableAt ℝ f x) {d : E} (h : HasDerivAt (fun t => f (ray x i A t)) d 0) : fderiv ℝ f x (EuclideanSpace.single (i, A) 1) = d := by
  have h1 : HasDerivAt (fun t => ray x i A t) (EuclideanSpace.single (i, A) (1 : ℝ) : P) 0 := by
    unfold ray
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (i, A) (1 : ℝ) : P)).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (ray x i A 0) := by rw [ray_zero]; exact hf.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).unique h

#print axioms trial_ray
#print axioms dcc_transverse
end
end FCP.ValleyTrial
