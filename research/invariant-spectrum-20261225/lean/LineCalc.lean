import Mathlib

/-! LOCAL CANDIDATE, not qualified. Second derivatives along the coordinate axes, away from the origin.

`D2 f f₁ f₂`: at every `x ≠ 0` and in every coordinate direction `p`, `f` has the derivative `f₁ p x`, and `f₁ p` has the derivative `f₂ p x` in the same direction. Closed under products and composition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FCP.LineCalc
noncomputable section
open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "B" => EuclideanSpace ℝ ι

/-- Coordinate direction. -/
abbrev e (p : ι) : B := EuclideanSpace.single p 1

/-- Derivative along `e p` at every `x ≠ 0`. -/
def D1 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (p : ι) (f f₁ : B → W) : Prop := ∀ x ≠ 0, HasDerivAt (fun t : ℝ => f (x + t • e p)) (f₁ x) 0

def D2 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : B → W) (f₁ f₂ : ι → B → W) : Prop := ∀ p, D1 p f (f₁ p) ∧ D1 p (f₁ p) (f₂ p)

section Rules
variable {W W' W'' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W''] {p : ι}

theorem D1.congr {f f₁ g₁ : B → W} (h : D1 p f f₁) (hg : ∀ x ≠ 0, f₁ x = g₁ x) : D1 p f g₁ := fun x hx => hg x hx ▸ h x hx
theorem D1.add {f f₁ g g₁ : B → W} (hf : D1 p f f₁) (hg : D1 p g g₁) : D1 p (fun x => f x + g x) (fun x => f₁ x + g₁ x) := fun x hx => (hf x hx).add (hg x hx)
theorem D1.const (c : W) : D1 p (fun _ : B => c) (fun _ => 0) := fun _ _ => hasDerivAt_const _ _

/-- Product rule for a continuous bilinear map. -/
theorem D1.bilin (β : W →L[ℝ] W' →L[ℝ] W'') {f f₁ : B → W} {g g₁ : B → W'} (hf : D1 p f f₁) (hg : D1 p g g₁) : D1 p (fun x => β (f x) (g x)) (fun x => β (f₁ x) (g x) + β (f x) (g₁ x)) := fun x hx => by
  have h := (β.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hf x hx)).clm_apply (hg x hx)
  simpa using h

/-- Composition with a function of one real variable. -/
theorem D1.comp {φ φ' : ℝ → W} {h h₁ : B → ℝ} (hh : D1 p h h₁) (hφ : ∀ x ≠ 0, HasDerivAt φ (φ' (h x)) (h x)) : D1 p (fun x => φ (h x)) (fun x => h₁ x • φ' (h x)) := fun x hx => by
  have h1 : HasDerivAt φ (φ' (h x)) (h (x + (0 : ℝ) • e p)) := by rw [zero_smul, add_zero]; exact hφ x hx
  exact h1.scomp (0 : ℝ) (hh x hx)

theorem D2.bilin (β : W →L[ℝ] W' →L[ℝ] W'') {f : B → W} {f₁ f₂ : ι → B → W} {g : B → W'} {g₁ g₂ : ι → B → W'} (hf : D2 f f₁ f₂) (hg : D2 g g₁ g₂) :
    D2 (fun x => β (f x) (g x)) (fun p x => β (f₁ p x) (g x) + β (f x) (g₁ p x)) (fun p x => β (f₂ p x) (g x) + (2 : ℝ) • β (f₁ p x) (g₁ p x) + β (f x) (g₂ p x)) := fun p => by
  refine ⟨(hf p).1.bilin β (hg p).1, (((hf p).2.bilin β (hg p).1).add ((hf p).1.bilin β (hg p).2)).congr fun x _ => ?_⟩
  change _ = β (f₂ p x) (g x) + (2 : ℝ) • β (f₁ p x) (g₁ p x) + β (f x) (g₂ p x)
  rw [two_smul]; abel

theorem D2.comp {φ φ' φ'' : ℝ → W} {h : B → ℝ} {h₁ h₂ : ι → B → ℝ} (hh : D2 h h₁ h₂) (hφ : ∀ x ≠ 0, HasDerivAt φ (φ' (h x)) (h x)) (hφ' : ∀ x ≠ 0, HasDerivAt φ' (φ'' (h x)) (h x)) :
    D2 (fun x => φ (h x)) (fun p x => h₁ p x • φ' (h x)) (fun p x => h₂ p x • φ' (h x) + (h₁ p x * h₁ p x) • φ'' (h x)) := fun p => by
  refine ⟨(hh p).1.comp hφ, ((hh p).2.bilin (ContinuousLinearMap.lsmul ℝ ℝ) ((hh p).1.comp hφ')).congr fun x _ => ?_⟩
  simp only [ContinuousLinearMap.lsmul_apply, smul_smul]
end Rules

/-! ### The norm. -/

theorem coord (p q : ι) : D1 p (fun x : B => x q) (fun _ => if q = p then 1 else 0) := fun x _ => by
  have h : ∀ t : ℝ, (x + t • e p) q = x q + t * (if q = p then 1 else 0) := fun t => by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  simp only [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if q = p then (1 : ℝ) else 0)).const_add (x q)

theorem norm_line {x : B} (hx : x ≠ 0) (p : ι) : HasDerivAt (fun t : ℝ => ‖x + t • e p‖) (x p / ‖x‖) 0 := by
  have h1 : ∀ t : ℝ, ‖x + t • e p‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x p + t ^ 2 := fun t => by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, EuclideanSpace.inner_single_right, PiLp.norm_single]
    simp; ring
  have h2 : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * t * x p + t ^ 2) (2 * x p) 0 := by
    have a1 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x p)
    have a2 := hasDerivAt_pow 2 (0 : ℝ)
    have a3 := (a1.const_add (‖x‖ ^ 2)).add a2
    convert a3 using 1
    · rfl
    · norm_num
  have h3 : (fun t : ℝ => ‖x + t • e p‖) = fun t => Real.sqrt (‖x‖ ^ 2 + 2 * t * x p + t ^ 2) := by
    funext t; rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [h3]
  have h4 := h2.sqrt (by simpa using hr.ne')
  convert h4 using 1
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_sq hr.le]
  rw [mul_div_mul_left _ _ two_ne_zero]

theorem radius : D2 (fun x : B => ‖x‖) (fun p x => x p / ‖x‖) (fun p x => 1 / ‖x‖ - x p * x p / ‖x‖ ^ 3) := fun p => by
  refine ⟨fun x hx => norm_line hx p, fun x hx => ?_⟩
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (coord p p x hx).div (norm_line hx p) (by simpa using hr)
  convert h using 1
  simp only [ite_true, zero_smul, add_zero]
  field_simp

/-- Composition with a function on `(0, ∞)`. -/
theorem radial {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {φ φ' φ'' : ℝ → W} (h1 : ∀ r > 0, HasDerivAt φ (φ' r) r) (h2 : ∀ r > 0, HasDerivAt φ' (φ'' r) r) :
    D2 (fun x : B => φ ‖x‖) (fun p x => (x p / ‖x‖) • φ' ‖x‖) (fun p x => (1 / ‖x‖ - x p * x p / ‖x‖ ^ 3) • φ' ‖x‖ + (x p / ‖x‖ * (x p / ‖x‖)) • φ'' ‖x‖) :=
  radius.comp (fun _ hx => h1 _ (norm_pos_iff.mpr hx)) fun _ hx => h2 _ (norm_pos_iff.mpr hx)

/-! ### Back to the Fréchet derivative. -/

/-- The second derivative of a smooth function, computed with `D2`. -/
theorem fderiv_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : B → W} {f₁ f₂ : ι → B → W} (h : D2 f f₁ f₂) (hf : ContDiff ℝ 2 f) {x : B} (hx : x ≠ 0) (p : ι) :
    fderiv ℝ f x (e p) = f₁ p x ∧ fderiv ℝ (fun y => fderiv ℝ f y (e p)) x (e p) = f₂ p x := by
  have key : ∀ {g g₁ : B → W}, D1 p g g₁ → Differentiable ℝ g → ∀ y ≠ 0, fderiv ℝ g y (e p) = g₁ y := fun {g g₁} hg hd y hy => by
    have h1 : HasDerivAt (fun t : ℝ => g (y + t • e p)) (fderiv ℝ g y (e p)) 0 := by
      have h2 : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • e p) := by rw [zero_smul, add_zero]; exact (hd y).hasFDerivAt
      have h3 : HasDerivAt (fun t : ℝ => y + t • e p) (e p) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e p)).const_add y
      exact h2.comp_hasDerivAt (0 : ℝ) h3
    exact h1.unique (hg y hy)
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd' : Differentiable ℝ fun y => fderiv ℝ f y (e p) := ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by norm_num)
  refine ⟨key (h p).1 hd x hx, ?_⟩
  have h1 : D1 p (fun y => fderiv ℝ f y (e p)) (f₂ p) := fun y hy => by
    refine ((h p).2 y hy).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun t : ℝ => y + t • e p) 0 := by fun_prop
    have ho : ∀ᶠ t : ℝ in 𝓝 0, y + t • e p ≠ 0 := hc.eventually_ne (by simpa using hy)
    filter_upwards [ho] with t ht
    exact key (h p).1 hd _ ht
  exact key h1 hd' x hx

#print axioms D2.bilin
#print axioms D2.comp
#print axioms radial
#print axioms fderiv_eq
end
end FCP.LineCalc
