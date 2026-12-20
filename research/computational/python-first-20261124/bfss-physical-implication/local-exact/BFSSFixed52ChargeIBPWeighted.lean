import BFSSFixed52ChargeIBP

/-! FIXED52 O4 (weighted): the charge integration-by-parts identity with a weight.

Same setting and the same four Clifford relations as `BFSSFixed52ChargeIBP`. For a real weight
`W` of temperate growth (for example `W x = ‖x‖²`, `hasTemperateGrowth_norm_sq`), write
`∂_d W` for its partial derivatives, `A_de = Σ_α (T α d)† T α e` and
`G_d = Σ_α (T α d)† B α ψ`. Then (`charge_ibp_weighted`)

  `(1/16) Σ_α ∫ W ‖Q α ψ‖²`
  `  = ∫ W (½ Σ_d ‖∂_d ψ‖² + u ‖ψ‖² + Re⟪ψ, (Z/√2) ψ⟫)`
  `    + ½ Σ_d ∫ ∂_d W · Re⟪ψ, ∂_d ψ⟫ − (1/32) Σ_{d,e} ∫ ∂_d W · Re⟪ψ, A_de ∂_e ψ⟫`
  `    − (1/(16√2)) Σ_d ∫ ∂_d W · Re(i ⟪ψ, G_d⟫)`.

The diagonal `d = e` of the second correction is `16 Re⟪ψ, ∂_d ψ⟫` (`A_dd = 16`) and cancels
against the first, so the corrections are the audit's
`−(1/32) Σ_{d≠e} ∂_d W Re⟪ψ, A_de ∂_e ψ⟫ − Re[i/(16√2) Σ_d ∂_d W ⟪ψ, C_d ψ⟫]` (§3). -/

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false

noncomputable section

namespace FCP.BFSSFixed52ChargeIBPWeighted

open MeasureTheory SchwartzMap LineDeriv FCP.BFSSFixed52ChargeIBP
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

local notation "E" => EuclideanSpace ℝ ι

theorem inner_rsmul_right (a b : V) (r : ℝ) : ⟪a, r • b⟫_ℂ = (r : ℂ) * ⟪a, b⟫_ℂ := by
  rw [← Complex.coe_smul, inner_smul_right]

/-- The weight as an operator field. -/
def Wop (W : E → ℝ) (x : E) : V →L[ℂ] V := W x • (1 : V →L[ℂ] V)

theorem Wop_growth {W : E → ℝ} (hW : W.HasTemperateGrowth) :
    (Wop (V := V) W).HasTemperateGrowth :=
  hW.smul (Function.HasTemperateGrowth.const (1 : V →L[ℂ] V))

/-- `W ψ`. -/
def wS {W : E → ℝ} (hW : W.HasTemperateGrowth) (f : 𝓢(E, V)) : 𝓢(E, V) :=
  opS (Wop_growth hW) f

theorem wS_apply {W : E → ℝ} (hW : W.HasTemperateGrowth) (f : 𝓢(E, V)) (x : E) :
    wS hW f x = W x • f x := by
  simp [wS, Wop]

/-- `∂_d W`. -/
def dW (W : E → ℝ) (d : ι) (x : E) : ℝ := fderiv ℝ W x (ed d)

theorem dpart_wS {W : E → ℝ} (hW : W.HasTemperateGrowth) (f : 𝓢(E, V)) (d : ι) (x : E) :
    dpart d (wS hW f) x = dW W d x • f x + W x • dpart d f x := by
  have hd : DifferentiableAt ℝ W x := (hW.1.differentiable (by simp)).differentiableAt
  have hfd : fderiv ℝ (Wop (V := V) W) x (ed d) = dW W d x • (1 : V →L[ℂ] V) := by
    have : Wop (V := V) W = fun y => W y • (1 : V →L[ℂ] V) := rfl
    rw [this, (hd.hasFDerivAt.smul_const (1 : V →L[ℂ] V)).fderiv]
    rfl
  simp only [dpart, wS, lineDeriv_opS, hfd]
  simp [Wop, add_comm]

/-- `(∂_d W) f` as a Schwartz function. -/
def dWS {W : E → ℝ} (hW : W.HasTemperateGrowth) (d : ι) (f : 𝓢(E, V)) : 𝓢(E, V) :=
  dpart d (wS hW f) - wS hW (dpart d f)

theorem dWS_apply {W : E → ℝ} (hW : W.HasTemperateGrowth) (d : ι) (f : 𝓢(E, V)) (x : E) :
    dWS hW d f x = dW W d x • f x := by
  simp [dWS, dpart_wS, wS_apply]

/-- Weighted integration by parts: `∫ W⟪∂_d ψ, g⟫ = −∫ ∂_d W ⟪ψ, g⟫ − ∫ W⟪ψ, ∂_d g⟫`. -/
theorem wibp {W : E → ℝ} (hW : W.HasTemperateGrowth) (psi g : 𝓢(E, V)) (d : ι) :
    (∫ x : E, (W x : ℂ) * ⟪dpart d psi x, g x⟫_ℂ) =
      -(∫ x : E, (dW W d x : ℂ) * ⟪psi x, g x⟫_ℂ) - ∫ x : E, (W x : ℂ) * ⟪psi x, dpart d g x⟫_ℂ := by
  have h := ibp psi (wS hW g) (ed d)
  change (∫ x : E, ⟪psi x, dpart d (wS hW g) x⟫_ℂ) = -∫ x : E, ⟪dpart d psi x, wS hW g x⟫_ℂ at h
  simp only [dpart_wS, wS_apply, inner_add_right, inner_rsmul_right] at h
  have i1 : Integrable (fun x : E => (dW W d x : ℂ) * ⟪psi x, g x⟫_ℂ) :=
    (inner_integrable psi (dWS hW d g)).congr
      (Filter.Eventually.of_forall fun x => by simp [dWS_apply, inner_rsmul_right])
  have i2 : Integrable (fun x : E => (W x : ℂ) * ⟪psi x, dpart d g x⟫_ℂ) :=
    (inner_integrable psi (wS hW (dpart d g))).congr
      (Filter.Eventually.of_forall fun x => by simp [wS_apply, inner_rsmul_right])
  rw [integral_add i1 i2] at h
  linear_combination h

theorem wint {W : E → ℝ} (hW : W.HasTemperateGrowth) (f g : 𝓢(E, V)) :
    Integrable (fun x : E => (W x : ℂ) * ⟪f x, g x⟫_ℂ) :=
  (inner_integrable f (wS hW g)).congr
    (Filter.Eventually.of_forall fun x => by simp [wS_apply, inner_rsmul_right])

theorem dwint {W : E → ℝ} (hW : W.HasTemperateGrowth) (d : ι) (f g : 𝓢(E, V)) :
    Integrable (fun x : E => (dW W d x : ℂ) * ⟪f x, g x⟫_ℂ) :=
  (inner_integrable f (dWS hW d g)).congr
    (Filter.Eventually.of_forall fun x => by simp [dWS_apply, inner_rsmul_right])

section Main

variable {S : Type*} [Fintype S]
variable (psi : 𝓢(EuclideanSpace ℝ ι, V)) (T : S → ι → V →L[ℂ] V)

/-- Pointwise symmetrization of the Hessian sum. -/
theorem hess (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0) (x : E) :
    (∑ d : ι, ∑ e : ι, Aop T d e (dpart d (dpart e psi) x)) =
      (16 : ℂ) • ∑ d : ι, dpart d (dpart d psi) x := by
  set H : ι → ι → V := fun d e => dpart d (dpart e psi) x with hH
  have hc (d e : ι) : H d e = H e d := by
    simp only [hH, dpart]
    rw [lineDeriv_comm]
  have hswap : (∑ d : ι, ∑ e : ι, Aop T d e (H d e)) = ∑ d : ι, ∑ e : ι, Aop T e d (H d e) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by rw [hc]
  have hsum : (∑ d : ι, ∑ e : ι, Aop T d e (H d e)) + ∑ d : ι, ∑ e : ι, Aop T d e (H d e) =
      (32 : ℂ) • ∑ d : ι, H d d := by
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    have hA (d e : ι) : Aop T d e (H d e) + Aop T e d (H d e) =
        if d = e then (32 : ℂ) • H d e else 0 := by
      rw [show Aop T d e (H d e) + Aop T e d (H d e) = (Aop T d e + Aop T e d) (H d e) from rfl, hT]
      split_ifs <;> simp
    simp_rw [← Finset.sum_add_distrib, hA]
    simp [Finset.smul_sum]
  have h2s : (2 : ℂ) • (∑ d : ι, ∑ e : ι, Aop T d e (H d e)) =
      (2 : ℂ) • ((16 : ℂ) • ∑ d : ι, H d d) := by
    rw [two_smul, hsum, smul_smul]
    norm_num
  exact smul_right_injective V (two_ne_zero) h2s

/-- (I_W) Weighted kinetic identity. -/
theorem kinetic_w (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    {W : E → ℝ} (hW : W.HasTemperateGrowth) :
    (∑ d : ι, ∑ e : ι, ∫ x : E, (W x : ℂ) * ⟪dpart d psi x, Aop T d e (dpart e psi x)⟫_ℂ) =
      16 * ∑ d : ι, (∫ x : E, (W x : ℂ) * ⟪dpart d psi x, dpart d psi x⟫_ℂ) +
        16 * ∑ d : ι, (∫ x : E, (dW W d x : ℂ) * ⟪psi x, dpart d psi x⟫_ℂ) -
        ∑ d : ι, ∑ e : ι, ∫ x : E, (dW W d x : ℂ) * ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ := by
  have h1 (d e : ι) : (∫ x : E, (W x : ℂ) * ⟪dpart d psi x, Aop T d e (dpart e psi x)⟫_ℂ) =
      -(∫ x : E, (dW W d x : ℂ) * ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ) -
        ∫ x : E, (W x : ℂ) * ⟪psi x, Aop T d e (dpart d (dpart e psi) x)⟫_ℂ := by
    have h := wibp hW psi (cop (Aop T d e) (dpart e psi)) d
    simp only [dpart, lineDeriv_cop] at h
    exact h
  have h2 (d : ι) : (∫ x : E, (W x : ℂ) * ⟪dpart d psi x, dpart d psi x⟫_ℂ) =
      -(∫ x : E, (dW W d x : ℂ) * ⟪psi x, dpart d psi x⟫_ℂ) -
        ∫ x : E, (W x : ℂ) * ⟪psi x, dpart d (dpart d psi) x⟫_ℂ :=
    wibp hW psi (dpart d psi) d
  have i1 (d e : ι) : Integrable (fun x : E =>
      (W x : ℂ) * ⟪psi x, Aop T d e (dpart d (dpart e psi) x)⟫_ℂ) :=
    wint hW psi (cop (Aop T d e) (dpart d (dpart e psi)))
  have i2 (d e : ι) : Integrable (fun x : E =>
      (dW W d x : ℂ) * ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ) :=
    dwint hW d psi (cop (Aop T d e) (dpart e psi))
  have i3 (d : ι) := wint hW psi (dpart d (dpart d psi))
  have hH : (∑ d : ι, ∑ e : ι, ∫ x : E, (W x : ℂ) * ⟪psi x, Aop T d e (dpart d (dpart e psi) x)⟫_ℂ) =
      16 * ∑ d : ι, ∫ x : E, (W x : ℂ) * ⟪psi x, dpart d (dpart d psi) x⟫_ℂ := by
    have L : (∑ d : ι, ∑ e : ι, ∫ x : E, (W x : ℂ) * ⟪psi x, Aop T d e (dpart d (dpart e psi) x)⟫_ℂ) =
        ∫ x : E, ∑ d : ι, ∑ e : ι, (W x : ℂ) * ⟪psi x, Aop T d e (dpart d (dpart e psi) x)⟫_ℂ := by
      rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun e _ => i1 d e]
      exact Finset.sum_congr rfl fun d _ => (integral_finsetSum _ fun e _ => i1 d e).symm
    rw [L, ← integral_finsetSum _ fun d _ => i3 d, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [← Finset.mul_sum, ← inner_sum, hess psi T hT x, inner_smul_right]
    ring
  simp_rw [h1, h2]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hH]
  ring

theorem G_pt {B : S → E → V →L[ℂ] V} (hB : ∀ α, (B α).HasTemperateGrowth) (d : ι) (x : E) :
    ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ = ∑ α, ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ := by
  rw [Gd_apply, inner_sum]
  simp_rw [ContinuousLinearMap.adjoint_inner_right]

theorem R_pt {B : S → E → V →L[ℂ] V} (hB : ∀ α, (B α).HasTemperateGrowth)
    (hskew : ∀ d x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L T α d =
      -∑ α, ContinuousLinearMap.adjoint (T α d) ∘L B α x) (d : ι) (x : E) :
    ⟪psi x, ∑ α, ContinuousLinearMap.adjoint (T α d) (B α x (dpart d psi x))⟫_ℂ =
      -(starRingEnd ℂ) ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ := by
  have h := congrArg (fun A : V →L[ℂ] V => A (dpart d psi x)) (hskew d x)
  simp at h
  rw [G_pt, ← neg_neg (∑ α, ContinuousLinearMap.adjoint (T α d) (B α x (dpart d psi x))), ← h,
    inner_neg_right, inner_sum, map_sum]
  simp_rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

theorem K_pt {B : S → E → V →L[ℂ] V} (hB : ∀ α, (B α).HasTemperateGrowth) (Z : E → V →L[ℂ] V)
    (hdiv : ∀ x, ∑ d, ∑ α, ContinuousLinearMap.adjoint (T α d) ∘L fderiv ℝ (B α) x (ed d) =
      (16 * Complex.I) • Z x) (x : E) :
    (∑ d : ι, ⟪psi x, Kd psi T hB d x⟫_ℂ) = (16 * Complex.I) * ⟪psi x, Z x (psi x)⟫_ℂ := by
  have h := congrArg (fun A : V →L[ℂ] V => A (psi x)) (hdiv x)
  simp at h
  rw [← inner_sum]
  simp_rw [Kd_apply]
  rw [h, inner_smul_right]

/-- (III_W) Weighted mixed term. -/
theorem cross_w (B : S → E → V →L[ℂ] V) (hB : ∀ α, (B α).HasTemperateGrowth) (Z : E → V →L[ℂ] V)
    (hskew : ∀ d x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L T α d =
      -∑ α, ContinuousLinearMap.adjoint (T α d) ∘L B α x)
    (hdiv : ∀ x, ∑ d, ∑ α, ContinuousLinearMap.adjoint (T α d) ∘L fderiv ℝ (B α) x (ed d) =
      (16 * Complex.I) • Z x) {W : E → ℝ} (hW : W.HasTemperateGrowth) :
    (∑ d : ι, ∑ α, ∫ x : E, (W x : ℂ) * ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ) -
        (starRingEnd ℂ) (∑ d : ι, ∑ α, ∫ x : E, (W x : ℂ) * ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ) =
      -(∑ d : ι, ∫ x : E, (dW W d x : ℂ) * ⟪psi x, Gd psi T hB d x⟫_ℂ) -
        (16 * Complex.I) * ∫ x : E, (W x : ℂ) * ⟪psi x, Z x (psi x)⟫_ℂ := by
  have hJ (d : ι) : (∑ α, ∫ x : E, (W x : ℂ) * ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ) =
      ∫ x : E, (W x : ℂ) * ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ := by
    have iTB (α : S) : Integrable (fun x : E =>
        (W x : ℂ) * ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ) :=
      wint hW (cop (T α d) (dpart d psi)) (opS (hB α) psi)
    rw [← integral_finsetSum _ fun α _ => iTB α]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [G_pt, Finset.mul_sum]
  have hd (d : ι) : (∫ x : E, (W x : ℂ) * ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ) -
      (starRingEnd ℂ) (∫ x : E, (W x : ℂ) * ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ) =
        -(∫ x : E, (dW W d x : ℂ) * ⟪psi x, Gd psi T hB d x⟫_ℂ) -
          ∫ x : E, (W x : ℂ) * ⟪psi x, Kd psi T hB d x⟫_ℂ := by
    have h := wibp hW psi (Gd psi T hB d) d
    set R := ∑ α, cop (ContinuousLinearMap.adjoint (T α d)) (opS (hB α) (dpart d psi)) with hR
    have hsplit : dpart d (Gd psi T hB d) = Kd psi T hB d + R := by
      rw [Kd]
      abel
    have hRx (x : E) : (W x : ℂ) * ⟪psi x, R x⟫_ℂ =
        -(starRingEnd ℂ) ((W x : ℂ) * ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ) := by
      rw [hR, sch_sum_apply]
      simp only [cop_apply, opS_apply]
      rw [R_pt psi T hB hskew d x, map_mul, Complex.conj_ofReal]
      ring
    have iK := wint hW psi (Kd psi T hB d)
    have iR := wint hW psi R
    rw [hsplit] at h
    simp only [add_apply, inner_add_right, mul_add] at h
    rw [integral_add iK iR] at h
    simp_rw [hRx] at h
    rw [integral_neg, integral_conj] at h
    linear_combination h
  simp_rw [hJ]
  rw [map_sum, ← Finset.sum_sub_distrib]
  simp_rw [hd]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun d _ => wint hW psi (Kd psi T hB d), ← integral_const_mul]
  have hK2 (x : E) : (∑ d : ι, (W x : ℂ) * ⟪psi x, Kd psi T hB d x⟫_ℂ) =
      16 * Complex.I * ((W x : ℂ) * ⟪psi x, Z x (psi x)⟫_ℂ) := by
    rw [← Finset.mul_sum, K_pt psi T hB Z hdiv x]
    ring
  simp_rw [hK2]

theorem int_mul_re (r : E → ℝ) {f : E → ℂ} (hf : Integrable (fun x : E => (r x : ℂ) * f x)) :
    (∫ x : E, r x * RCLike.re (f x)) = RCLike.re (∫ x : E, (r x : ℂ) * f x) := by
  rw [← integral_re hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp

/-- The weighted charge integration-by-parts identity (O4). -/
theorem charge_ibp_weighted (B : S → E → V →L[ℂ] V) (hB : ∀ α, (B α).HasTemperateGrowth)
    (u : E → ℝ) (Z : E → V →L[ℂ] V)
    (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (hBB : ∀ x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L B α x = ((16 * u x : ℝ) : ℂ) • 1)
    (hskew : ∀ d x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L T α d =
      -∑ α, ContinuousLinearMap.adjoint (T α d) ∘L B α x)
    (hdiv : ∀ x, ∑ d, ∑ α, ContinuousLinearMap.adjoint (T α d) ∘L fderiv ℝ (B α) x (ed d) =
      (16 * Complex.I) • Z x) {W : E → ℝ} (hW : W.HasTemperateGrowth) :
    (1 / 16 : ℝ) * ∑ α, ∫ x : E, W x *
        ‖(-Complex.I / (Real.sqrt 2 : ℂ)) • ∑ d : ι, T α d (dpart d psi x) + B α x (psi x)‖ ^ 2 =
      (∫ x : E, W x * ((1 / 2 : ℝ) * ∑ d : ι, ‖dpart d psi x‖ ^ 2 + u x * ‖psi x‖ ^ 2 +
        RCLike.re ⟪psi x, ((1 / Real.sqrt 2 : ℝ) : ℂ) • Z x (psi x)⟫_ℂ)) +
      (1 / 2 : ℝ) * ∑ d : ι, (∫ x : E, dW W d x * RCLike.re ⟪psi x, dpart d psi x⟫_ℂ) -
      (1 / 32 : ℝ) * ∑ d : ι, ∑ e : ι,
        (∫ x : E, dW W d x * RCLike.re ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ) -
      (1 / (16 * Real.sqrt 2) : ℝ) * ∑ d : ι,
        (∫ x : E, dW W d x * RCLike.re (Complex.I * ⟪psi x, Gd psi T hB d x⟫_ℂ)) := by
  set c : ℂ := -Complex.I / (Real.sqrt 2 : ℂ) with hc_def
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hcc : (starRingEnd ℂ) c * c = 1 / 2 := by
    rw [hc_def, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal]
    field_simp
    rw [h2]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcv : (starRingEnd ℂ) c = Complex.I / (Real.sqrt 2 : ℂ) := by
    rw [hc_def, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  let Ks (α : S) : 𝓢(E, V) := ∑ d : ι, cop (T α d) (dpart d psi)
  let Ps (α : S) : 𝓢(E, V) := opS (hB α) psi
  have hK (α : S) (x : E) : Ks α x = ∑ d : ι, T α d (dpart d psi x) := by simp [Ks]
  have hP (α : S) (x : E) : Ps α x = B α x (psi x) := rfl
  have hQ (α : S) (x : E) :
      (W x : ℂ) * ⟪c • Ks α x + Ps α x, c • Ks α x + Ps α x⟫_ℂ =
        (1 / 2 : ℂ) * ((W x : ℂ) * ⟪Ks α x, Ks α x⟫_ℂ) +
          ((starRingEnd ℂ) c * ((W x : ℂ) * ⟪Ks α x, Ps α x⟫_ℂ) +
            c * ((W x : ℂ) * ⟪Ps α x, Ks α x⟫_ℂ)) + (W x : ℂ) * ⟪Ps α x, Ps α x⟫_ℂ := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    rw [← hcc]
    ring
  have iKK (α : S) := wint hW (Ks α) (Ks α)
  have iKP (α : S) := wint hW (Ks α) (Ps α)
  have iPK (α : S) := wint hW (Ps α) (Ks α)
  have iPP (α : S) := wint hW (Ps α) (Ps α)
  have iQ (α : S) : Integrable (fun x : E =>
      (W x : ℂ) * ⟪c • Ks α x + Ps α x, c • Ks α x + Ps α x⟫_ℂ) :=
    wint hW (c • Ks α + Ps α) (c • Ks α + Ps α)
  have hQi (α : S) : (∫ x : E, (W x : ℂ) * ⟪c • Ks α x + Ps α x, c • Ks α x + Ps α x⟫_ℂ) =
      (1 / 2 : ℂ) * (∫ x : E, (W x : ℂ) * ⟪Ks α x, Ks α x⟫_ℂ) +
        ((starRingEnd ℂ) c * (∫ x : E, (W x : ℂ) * ⟪Ks α x, Ps α x⟫_ℂ) +
          c * (starRingEnd ℂ) (∫ x : E, (W x : ℂ) * ⟪Ks α x, Ps α x⟫_ℂ)) +
        ∫ x : E, (W x : ℂ) * ⟪Ps α x, Ps α x⟫_ℂ := by
    have hc2 : (∫ x : E, (W x : ℂ) * ⟪Ps α x, Ks α x⟫_ℂ) =
        (starRingEnd ℂ) (∫ x : E, (W x : ℂ) * ⟪Ks α x, Ps α x⟫_ℂ) := by
      rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [map_mul, Complex.conj_ofReal, inner_conj_symm]
    simp_rw [hQ]
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, hc2]
    · exact (iKP α).const_mul _
    · exact (iPK α).const_mul _
    · exact (iKK α).const_mul _
    · exact ((iKP α).const_mul _).add ((iPK α).const_mul _)
    · exact ((iKK α).const_mul _).add (((iKP α).const_mul _).add ((iPK α).const_mul _))
    · exact iPP α
  have iDAD (d e : ι) : Integrable (fun x : E =>
      (W x : ℂ) * ⟪dpart d psi x, Aop T d e (dpart e psi x)⟫_ℂ) :=
    wint hW (dpart d psi) (cop (Aop T d e) (dpart e psi))
  have iTB (d : ι) (α : S) : Integrable (fun x : E =>
      (W x : ℂ) * ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ) :=
    wint hW (cop (T α d) (dpart d psi)) (Ps α)
  have hKK : (∑ α, ∫ x : E, (W x : ℂ) * ⟪Ks α x, Ks α x⟫_ℂ) =
      ∑ d : ι, ∑ e : ι, ∫ x : E, (W x : ℂ) * ⟪dpart d psi x, Aop T d e (dpart e psi x)⟫_ℂ := by
    have hpt (x : E) : (∑ α, (W x : ℂ) * ⟪Ks α x, Ks α x⟫_ℂ) =
        ∑ d : ι, ∑ e : ι, (W x : ℂ) * ⟪dpart d psi x, Aop T d e (dpart e psi x)⟫_ℂ := by
      simp only [← Finset.mul_sum]
      congr 1
      calc (∑ α, ⟪Ks α x, Ks α x⟫_ℂ)
          = ∑ α, ∑ d : ι, ∑ e : ι, ⟪T α d (dpart d psi x), T α e (dpart e psi x)⟫_ℂ := by
            simp only [hK, sum_inner, inner_sum]
            exact Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = ∑ d : ι, ∑ e : ι, ∑ α, ⟪T α d (dpart d psi x), T α e (dpart e psi x)⟫_ℂ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
            simp [Aop, inner_sum, ContinuousLinearMap.adjoint_inner_right]
    rw [← integral_finsetSum _ fun α _ => iKK α]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun e _ => iDAD d e]
    exact Finset.sum_congr rfl fun d _ => integral_finsetSum _ fun e _ => iDAD d e
  have hKP : (∑ α, ∫ x : E, (W x : ℂ) * ⟪Ks α x, Ps α x⟫_ℂ) =
      ∑ d : ι, ∑ α, ∫ x : E, (W x : ℂ) * ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ := by
    have hpt (α : S) (x : E) : (W x : ℂ) * ⟪Ks α x, Ps α x⟫_ℂ =
        ∑ d : ι, (W x : ℂ) * ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ := by
      rw [hK, hP, sum_inner, Finset.mul_sum]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => integral_finsetSum _ fun d _ => iTB d α
  have hPP : (∑ α, ∫ x : E, (W x : ℂ) * ⟪Ps α x, Ps α x⟫_ℂ) =
      16 * ∫ x : E, (W x : ℂ) * ((u x : ℂ) * ⟪psi x, psi x⟫_ℂ) := by
    rw [← integral_finsetSum _ fun α _ => iPP α, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [← Finset.mul_sum, hP]
    rw [potential psi B u hBB x]
    push_cast
    ring
  -- integrability of the right-hand pieces
  have iU : Integrable (fun x : E => (W x : ℂ) * ((u x : ℂ) * ⟪psi x, psi x⟫_ℂ)) := by
    have h := (integrable_finsetSum Finset.univ fun α _ => iPP α).const_mul (1 / 16 : ℂ)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hP, ← Finset.mul_sum]
    rw [potential psi B u hBB x]
    push_cast
    ring
  have iZ : Integrable (fun x : E => (W x : ℂ) * ⟪psi x, Z x (psi x)⟫_ℂ) := by
    have h := (integrable_finsetSum Finset.univ fun d _ => wint hW psi (Kd psi T hB d)).const_mul
      (16 * Complex.I)⁻¹
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Finset.mul_sum, K_pt psi T hB Z hdiv x, ← mul_assoc, ← mul_assoc,
      mul_comm ((16 * Complex.I)⁻¹) (W x : ℂ), mul_assoc (W x : ℂ), inv_mul_cancel₀ (by simp), mul_one]
  have iDD (d : ι) := wint hW (dpart d psi) (dpart d psi)
  -- left side as a real part
  have hL (α : S) : (∫ x : E, W x *
      ‖c • ∑ d : ι, T α d (dpart d psi x) + B α x (psi x)‖ ^ 2) =
        RCLike.re (∫ x : E, (W x : ℂ) * ⟪c • Ks α x + Ps α x, c • Ks α x + Ps α x⟫_ℂ) := by
    rw [← int_mul_re W (iQ α)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hK, hP]
    congr 1
    exact norm_sq_eq_re_inner _
  have hR1 : (∫ x : E, W x * ((1 / 2 : ℝ) * ∑ d : ι, ‖dpart d psi x‖ ^ 2 + u x * ‖psi x‖ ^ 2 +
      RCLike.re ⟪psi x, ((1 / Real.sqrt 2 : ℝ) : ℂ) • Z x (psi x)⟫_ℂ)) =
      RCLike.re ((1 / 2 : ℂ) * ∑ d : ι, (∫ x : E, (W x : ℂ) * ⟪dpart d psi x, dpart d psi x⟫_ℂ) +
        (∫ x : E, (W x : ℂ) * ((u x : ℂ) * ⟪psi x, psi x⟫_ℂ)) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ∫ x : E, (W x : ℂ) * ⟪psi x, Z x (psi x)⟫_ℂ) := by
    have iF : Integrable (fun x : E => (1 / 2 : ℂ) * ∑ d : ι, (W x : ℂ) * ⟪dpart d psi x, dpart d psi x⟫_ℂ +
        (W x : ℂ) * ((u x : ℂ) * ⟪psi x, psi x⟫_ℂ) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((W x : ℂ) * ⟪psi x, Z x (psi x)⟫_ℂ)) :=
      (((integrable_finsetSum _ fun d _ => iDD d).const_mul _).add iU).add (iZ.const_mul _)
    have hF : (∫ x : E, (1 / 2 : ℂ) * ∑ d : ι, (W x : ℂ) * ⟪dpart d psi x, dpart d psi x⟫_ℂ +
        (W x : ℂ) * ((u x : ℂ) * ⟪psi x, psi x⟫_ℂ) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((W x : ℂ) * ⟪psi x, Z x (psi x)⟫_ℂ)) =
        (1 / 2 : ℂ) * ∑ d : ι, (∫ x : E, (W x : ℂ) * ⟪dpart d psi x, dpart d psi x⟫_ℂ) +
          (∫ x : E, (W x : ℂ) * ((u x : ℂ) * ⟪psi x, psi x⟫_ℂ)) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ∫ x : E, (W x : ℂ) * ⟪psi x, Z x (psi x)⟫_ℂ := by
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun d _ => iDD d]
      · exact (integrable_finsetSum _ fun d _ => iDD d).const_mul _
      · exact iU
      · exact ((integrable_finsetSum _ fun d _ => iDD d).const_mul _).add iU
      · exact iZ.const_mul _
    rw [← hF, ← integral_re iF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [inner_smul_right, map_add, norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp
    rw [← Finset.mul_sum]
    ring
  have hR2 : (∑ d : ι, ∫ x : E, dW W d x * RCLike.re ⟪psi x, dpart d psi x⟫_ℂ) =
      RCLike.re (∑ d : ι, ∫ x : E, (dW W d x : ℂ) * ⟪psi x, dpart d psi x⟫_ℂ) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => int_mul_re _ (dwint hW d psi (dpart d psi))
  have hR3 : (∑ d : ι, ∑ e : ι, ∫ x : E, dW W d x * RCLike.re ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ) =
      RCLike.re (∑ d : ι, ∑ e : ι, ∫ x : E, (dW W d x : ℂ) * ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ) := by
    simp only [map_sum]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
      int_mul_re _ (dwint hW d psi (cop (Aop T d e) (dpart e psi)))
  have hR4 : (∑ d : ι, ∫ x : E, dW W d x * RCLike.re (Complex.I * ⟪psi x, Gd psi T hB d x⟫_ℂ)) =
      RCLike.re (Complex.I * ∑ d : ι, ∫ x : E, (dW W d x : ℂ) * ⟪psi x, Gd psi T hB d x⟫_ℂ) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hi : Integrable (fun x : E =>
        (dW W d x : ℂ) * (Complex.I * ⟪psi x, Gd psi T hB d x⟫_ℂ)) :=
      ((dwint hW d psi (Gd psi T hB d)).const_mul Complex.I).congr
        (Filter.Eventually.of_forall fun x => by ring)
    rw [← integral_const_mul, int_mul_re _ hi]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring
  have hx := cross_w psi T B hB Z hskew hdiv hW
  have hk := kinetic_w psi T hT hW
  have key : (∑ α, ∫ x : E, (W x : ℂ) * ⟪c • Ks α x + Ps α x, c • Ks α x + Ps α x⟫_ℂ) =
      16 * (((1 / 2 : ℂ) * ∑ d : ι, (∫ x : E, (W x : ℂ) * ⟪dpart d psi x, dpart d psi x⟫_ℂ) +
        (∫ x : E, (W x : ℂ) * ((u x : ℂ) * ⟪psi x, psi x⟫_ℂ)) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ∫ x : E, (W x : ℂ) * ⟪psi x, Z x (psi x)⟫_ℂ) +
        (1 / 2 : ℂ) * (∑ d : ι, ∫ x : E, (dW W d x : ℂ) * ⟪psi x, dpart d psi x⟫_ℂ) -
        (1 / 32 : ℂ) * (∑ d : ι, ∑ e : ι, ∫ x : E, (dW W d x : ℂ) * ⟪psi x, Aop T d e (dpart e psi x)⟫_ℂ) -
        ((1 / (16 * Real.sqrt 2) : ℝ) : ℂ) *
          (Complex.I * ∑ d : ι, ∫ x : E, (dW W d x : ℂ) * ⟪psi x, Gd psi T hB d x⟫_ℂ)) := by
    simp_rw [hQi]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, hKK, hKP, hPP, hk, hcv]
    rw [hc_def]
    push_cast
    linear_combination (Complex.I / (Real.sqrt 2 : ℂ)) * hx +
      (-16 * (∫ x : E, (W x : ℂ) * ⟪psi x, Z x (psi x)⟫_ℂ) / (Real.sqrt 2 : ℂ)) * Complex.I_sq
  rw [hR1, hR2, hR3, hR4]
  simp_rw [hL]
  rw [← map_sum, key]
  simp
  left
  rw [inv_eq_one_div, eq_div_iff (by positivity)]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Main

#print axioms kinetic_w
#print axioms cross_w
#print axioms charge_ibp_weighted

end FCP.BFSSFixed52ChargeIBPWeighted
