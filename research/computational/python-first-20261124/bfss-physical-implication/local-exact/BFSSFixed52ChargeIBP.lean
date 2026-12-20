import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! FIXED52 O4 (unweighted): the charge integration-by-parts identity, abstractly.

Let `E = EuclideanSpace ℝ ι` and `V` a complex Hilbert space. For a Schwartz function
`ψ : 𝓢(E, V)`, constant operators `T α d` and operator fields `B α` of temperate growth, put

  `Q α ψ x = (−i/√2) Σ_d T α d (∂_d ψ x) + B α x (ψ x)`.

Assume the Clifford relations of the final analytical audit (§3):

* `Σ_α (T α d)† T α e + (T α e)† T α d = 32 δ_de`,
* `Σ_α (B α x)† B α x = 16 u(x)`,
* `Σ_α (B α x)† T α d = −Σ_α (T α d)† B α x`,
* `Σ_d Σ_α (T α d)† ∂_d B α x = 16 i Z(x)`.

Then (`charge_ibp`)

  `(1/16) Σ_α ∫ ‖Q α ψ‖² = ∫ (½ Σ_d ‖∂_d ψ‖² + u ‖ψ‖² + Re⟪ψ, (Z/√2) ψ⟫)`.

This is O4 for the unit weight, i.e. the `H` integrand of the audit. It has two parts:
second derivatives commute (C²) so the antisymmetric kinetic part drops after two integrations
by parts, and the mixed term is a divergence. No property of the BFSS data is assumed beyond the
four displayed relations. -/

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false

noncomputable section

namespace FCP.BFSSFixed52ChargeIBP

open MeasureTheory SchwartzMap LineDeriv
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

local notation "E" => EuclideanSpace ℝ ι

/-- Coordinate direction. -/
def ed (d : ι) : E := EuclideanSpace.single d 1

/-- Partial derivative of a Schwartz function. -/
def dpart (d : ι) (f : 𝓢(E, V)) : 𝓢(E, V) := ∂_{ed d} f

theorem dpart_apply (d : ι) (f : 𝓢(E, V)) (x : E) : dpart d f x = fderiv ℝ (f : E → V) x (ed d) :=
  lineDerivOp_apply_eq_fderiv _ _ _

/-! ### Bilinear maps -/

/-- The complex inner product as a real-bilinear continuous map. -/
def innerL : V →L[ℝ] V →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun a b => ⟪a, b⟫_ℂ) (fun a a' b => inner_add_left a a' b)
      (fun r a b => by simp [← Complex.coe_smul, inner_smul_left])
      (fun a b b' => inner_add_right a b b')
      (fun r a b => by simp [← Complex.coe_smul, inner_smul_right]))
    1 (fun a b => by simpa using norm_inner_le_norm a b)

@[simp] theorem innerL_apply (a b : V) : innerL a b = ⟪a, b⟫_ℂ := rfl

/-- Application of a complex operator, as a real-bilinear continuous map. -/
def applyL : V →L[ℝ] (V →L[ℂ] V) →L[ℝ] V :=
  ((ContinuousLinearMap.apply ℂ V : V →L[ℂ] (V →L[ℂ] V) →L[ℂ] V)).bilinearRestrictScalars ℝ

@[simp] theorem applyL_apply (v : V) (M : V →L[ℂ] V) : applyL v M = M v := rfl

/-- `x ↦ M x (f x)` for an operator field of temperate growth. -/
def opS {M : E → V →L[ℂ] V} (hM : M.HasTemperateGrowth) (f : 𝓢(E, V)) : 𝓢(E, V) :=
  bilinLeftCLM applyL hM f

@[simp] theorem opS_apply {M : E → V →L[ℂ] V} (hM : M.HasTemperateGrowth) (f : 𝓢(E, V)) (x : E) :
    opS hM f x = M x (f x) := rfl

theorem inner_integrable (f g : 𝓢(E, V)) : Integrable (fun x => ⟪f x, g x⟫_ℂ) :=
  (bilinLeftCLM innerL g.hasTemperateGrowth f).integrable

/-- Integration by parts for the inner product. -/
theorem ibp (f g : 𝓢(E, V)) (v : E) :
    ∫ x : E, ⟪f x, ∂_{v} g x⟫_ℂ = -∫ x : E, ⟪∂_{v} f x, g x⟫_ℂ :=
  integral_bilinear_lineDerivOp_right_eq_neg_left f g innerL v

theorem lineDeriv_opS {M : E → V →L[ℂ] V} (hM : M.HasTemperateGrowth) (f : 𝓢(E, V)) (v x : E) :
    ∂_{v} (opS hM f) x = M x (∂_{v} f x) + fderiv ℝ M x v (f x) := by
  rw [lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv]
  have hd : DifferentiableAt ℝ M x := (hM.1.differentiable (by simp)).differentiableAt
  have h := applyL.fderiv_of_bilinear (f.differentiableAt (x := x)) hd
  change fderiv ℝ (fun y => applyL (f y) (M y)) x v = _
  rw [h]
  simp [add_comm]

/-- Second derivatives of a Schwartz function commute. -/
theorem lineDeriv_comm (f : 𝓢(E, V)) (v w : E) : ∂_{v} (∂_{w} f) = ∂_{w} (∂_{v} f) := by
  ext x
  have hs : IsSymmSndFDerivAt ℝ (f : E → V) x :=
    ((f.smooth ⊤).contDiffAt).isSymmSndFDerivAt (by simp)
  have hc : DifferentiableAt ℝ (fderiv ℝ (f : E → V)) x := by
    have h := (fderivCLM ℝ E V f).differentiableAt (x := x)
    have hfun : ((fderivCLM ℝ E V f : 𝓢(E, E →L[ℝ] V)) : E → E →L[ℝ] V) = fderiv ℝ (f : E → V) :=
      funext (fderivCLM_apply ℝ f)
    rwa [hfun] at h
  have key (a b : E) : ∂_{a} (∂_{b} f) x = fderiv ℝ (fderiv ℝ (f : E → V)) x a b := by
    rw [lineDerivOp_apply_eq_fderiv]
    have : (fun y => ∂_{b} f y) = fun y => fderiv ℝ (f : E → V) y b := by
      funext y; rw [lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (fun y => ∂_{b} f y) x a = _
    rw [this, fderiv_clm_apply hc (differentiableAt_const b)]
    simp
  rw [key, key, hs]

/-- A constant operator acting on a Schwartz function. -/
def cop (A : V →L[ℂ] V) (f : 𝓢(E, V)) : 𝓢(E, V) :=
  opS (Function.HasTemperateGrowth.const A) f

@[simp] theorem cop_apply (A : V →L[ℂ] V) (f : 𝓢(E, V)) (x : E) : cop A f x = A (f x) := rfl

theorem lineDeriv_cop (A : V →L[ℂ] V) (f : 𝓢(E, V)) (v : E) : ∂_{v} (cop A f) = cop A (∂_{v} f) := by
  ext x
  rw [cop, lineDeriv_opS]
  simp

/-! ### The three integral identities -/

section Main

variable {S : Type*} [Fintype S]
variable (psi : 𝓢(EuclideanSpace ℝ ι, V)) (T : S → ι → V →L[ℂ] V)

/-- `A_de = Σ_α (T α d)† T α e`. -/
def Aop (d e : ι) : V →L[ℂ] V := ∑ α, ContinuousLinearMap.adjoint (T α d) ∘L T α e

/-- (I) Kinetic identity. -/
theorem kinetic (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0) :
    (∑ d : ι, ∑ e : ι, ∫ x : E, ⟪dpart d psi x, Aop T d e (dpart e psi x)⟫_ℂ) = 16 * ∑ d : ι, ∫ x : E, ⟪(dpart d psi : 𝓢(E, V)) x, dpart d psi x⟫_ℂ := by
  -- one integration by parts on every term
  have h1 (d e : ι) : (∫ x : E, ⟪dpart d psi x, Aop T d e (dpart e psi x)⟫_ℂ) =
      -∫ x : E, ⟪psi x, Aop T d e (dpart d (dpart e psi) x)⟫_ℂ := by
    have := ibp psi (cop (Aop T d e) (dpart e psi)) (ed d)
    rw [lineDeriv_cop] at this
    change (∫ x : E, ⟪psi x, Aop T d e (dpart d (dpart e psi) x)⟫_ℂ) =
      -∫ x : E, ⟪dpart d psi x, Aop T d e (dpart e psi x)⟫_ℂ at this
    rw [this, neg_neg]
  have h2 (d : ι) : (∫ x : E, ⟪(dpart d psi : 𝓢(E, V)) x, dpart d psi x⟫_ℂ) = -∫ x : E, ⟪psi x, dpart d (dpart d psi) x⟫_ℂ := by
    have := ibp psi (dpart d psi) (ed d)
    change (∫ x : E, ⟪psi x, dpart d (dpart d psi) x⟫_ℂ) = -∫ x : E, ⟪(dpart d psi : 𝓢(E, V)) x, dpart d psi x⟫_ℂ at this
    rw [this, neg_neg]
  -- pointwise symmetrization of the Hessian sum
  have hpt (x : E) : (∑ d : ι, ∑ e : ι, Aop T d e (dpart d (dpart e psi) x)) =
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
    have h2s : (2 : ℂ) • (∑ d : ι, ∑ e : ι, Aop T d e (H d e)) = (2 : ℂ) • ((16 : ℂ) • ∑ d : ι, H d d) := by
      rw [two_smul, hsum, smul_smul]
      norm_num
    exact smul_right_injective V (two_ne_zero) h2s
  have hint (d e : ι) : Integrable (fun x : E => ⟪psi x, Aop T d e (dpart d (dpart e psi) x)⟫_ℂ) :=
    inner_integrable psi (cop (Aop T d e) (dpart d (dpart e psi)))
  have hint2 (d : ι) : Integrable (fun x : E => ⟪psi x, dpart d (dpart d psi) x⟫_ℂ) :=
    inner_integrable psi (dpart d (dpart d psi))
  simp_rw [h1, h2]
  simp only [Finset.sum_neg_distrib, mul_neg]
  congr 1
  have L : (∑ d : ι, ∑ e : ι, ∫ x : E, ⟪psi x, Aop T d e (dpart d (dpart e psi) x)⟫_ℂ) =
      ∫ x : E, ∑ d : ι, ∑ e : ι, ⟪psi x, Aop T d e (dpart d (dpart e psi) x)⟫_ℂ := by
    rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun e _ => hint d e]
    exact Finset.sum_congr rfl fun d _ => (integral_finsetSum _ fun e _ => hint d e).symm
  rw [L, ← integral_finsetSum _ fun d _ => hint2 d, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [← inner_sum, hpt x, inner_smul_right]

theorem sch_sum_apply {κ : Type*} (s : Finset κ) (f : κ → 𝓢(E, V)) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem dpart_sum {κ : Type*} (s : Finset κ) (f : κ → 𝓢(E, V)) (d : ι) :
    dpart d (∑ i ∈ s, f i) = ∑ i ∈ s, dpart d (f i) :=
  lineDerivOp_sum _ _ _

/-- (II) Potential identity, pointwise. -/
theorem potential (B : S → E → V →L[ℂ] V) (u : E → ℝ)
    (hBB : ∀ x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L B α x = ((16 * u x : ℝ) : ℂ) • 1) (x : E) :
    (∑ α, ⟪B α x (psi x), B α x (psi x)⟫_ℂ) = ((16 * u x : ℝ) : ℂ) * ⟪psi x, psi x⟫_ℂ := by
  have h := congrArg (fun A : V →L[ℂ] V => A (psi x)) (hBB x)
  simp at h
  simp_rw [← ContinuousLinearMap.adjoint_inner_right]
  rw [← inner_sum, h, inner_smul_right]
  push_cast
  ring

/-- `G_d = Σ_α (T α d)† B α ψ`. -/
def Gd {B : S → E → V →L[ℂ] V} (hB : ∀ α, (B α).HasTemperateGrowth) (d : ι) : 𝓢(E, V) :=
  ∑ α, cop (ContinuousLinearMap.adjoint (T α d)) (opS (hB α) psi)

theorem Gd_apply {B : S → E → V →L[ℂ] V} (hB : ∀ α, (B α).HasTemperateGrowth) (d : ι) (x : E) :
    Gd psi T hB d x = ∑ α, ContinuousLinearMap.adjoint (T α d) (B α x (psi x)) := by
  simp [Gd]

/-- `K_d = ∂_d G_d − Σ_α (T α d)† B α ∂_d ψ`, pointwise `Σ_α (T α d)† (∂_d B α) ψ`. -/
def Kd {B : S → E → V →L[ℂ] V} (hB : ∀ α, (B α).HasTemperateGrowth) (d : ι) : 𝓢(E, V) :=
  dpart d (Gd psi T hB d) - ∑ α, cop (ContinuousLinearMap.adjoint (T α d)) (opS (hB α) (dpart d psi))

theorem Kd_apply {B : S → E → V →L[ℂ] V} (hB : ∀ α, (B α).HasTemperateGrowth) (d : ι) (x : E) :
    Kd psi T hB d x = ∑ α, ContinuousLinearMap.adjoint (T α d) (fderiv ℝ (B α) x (ed d) (psi x)) := by
  simp [Kd, Gd, dpart, lineDeriv_cop, lineDeriv_opS, ← Finset.sum_sub_distrib]

/-- (III) The mixed term is a divergence. -/
theorem cross (B : S → E → V →L[ℂ] V) (hB : ∀ α, (B α).HasTemperateGrowth) (Z : E → V →L[ℂ] V)
    (hskew : ∀ d x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L T α d =
      -∑ α, ContinuousLinearMap.adjoint (T α d) ∘L B α x)
    (hdiv : ∀ x, ∑ d, ∑ α, ContinuousLinearMap.adjoint (T α d) ∘L fderiv ℝ (B α) x (ed d) =
      (16 * Complex.I) • Z x) :
    (∑ d : ι, ∑ α, ∫ x : E, ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ) -
        (starRingEnd ℂ) (∑ d : ι, ∑ α, ∫ x : E, ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ) =
      -(16 * Complex.I) * ∫ x : E, ⟪psi x, Z x (psi x)⟫_ℂ := by
  have hA (d : ι) (x : E) : ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ =
      ∑ α, ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ := by
    rw [Gd_apply, inner_sum]
    simp_rw [ContinuousLinearMap.adjoint_inner_right]
  have hIa (d : ι) (α : S) : Integrable (fun x : E => ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ) :=
    inner_integrable (cop (T α d) (dpart d psi)) (opS (hB α) psi)
  have hJ (d : ι) : (∑ α, ∫ x : E, ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ) =
      ∫ x : E, ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ := by
    rw [← integral_finsetSum _ fun α _ => hIa d α]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hA d x).symm)
  have hB1 (d : ι) : (∫ x : E, ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ) -
      (starRingEnd ℂ) (∫ x : E, ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ) =
        -∫ x : E, ⟪psi x, Kd psi T hB d x⟫_ℂ := by
    have hibp := ibp psi (Gd psi T hB d) (ed d)
    change (∫ x : E, ⟪psi x, dpart d (Gd psi T hB d) x⟫_ℂ) =
      -∫ x : E, ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ at hibp
    set R := ∑ α, cop (ContinuousLinearMap.adjoint (T α d)) (opS (hB α) (dpart d psi)) with hR
    have hsplit : dpart d (Gd psi T hB d) = Kd psi T hB d + R := by
      rw [Kd]
      abel
    have hR_pt (x : E) : ⟪psi x, R x⟫_ℂ = -(starRingEnd ℂ) ⟪dpart d psi x, Gd psi T hB d x⟫_ℂ := by
      have h := congrArg (fun A : V →L[ℂ] V => A (dpart d psi x)) (hskew d x)
      simp at h
      rw [hR, sch_sum_apply, hA]
      simp only [cop_apply, opS_apply]
      rw [← neg_neg (∑ α, ContinuousLinearMap.adjoint (T α d) (B α x (dpart d psi x))), ← h,
        inner_neg_right, inner_sum, map_sum]
      simp_rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    have hIK := inner_integrable psi (Kd psi T hB d)
    have hIR := inner_integrable psi R
    rw [hsplit] at hibp
    simp only [add_apply, inner_add_right] at hibp
    rw [integral_add hIK hIR] at hibp
    simp_rw [hR_pt] at hibp
    rw [integral_neg, integral_conj] at hibp
    linear_combination hibp
  have hK (x : E) : (∑ d : ι, ⟪psi x, Kd psi T hB d x⟫_ℂ) =
      (16 * Complex.I) * ⟪psi x, Z x (psi x)⟫_ℂ := by
    have h := congrArg (fun A : V →L[ℂ] V => A (psi x)) (hdiv x)
    simp at h
    rw [← inner_sum]
    simp_rw [Kd_apply]
    rw [h, inner_smul_right]
  simp_rw [hJ]
  rw [map_sum, ← Finset.sum_sub_distrib]
  simp_rw [hB1]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun d _ => inner_integrable psi (Kd psi T hB d)]
  simp_rw [hK]
  rw [integral_const_mul]
  ring

/-- The charge integration-by-parts identity (O4, unit weight). -/
theorem charge_ibp (B : S → E → V →L[ℂ] V) (hB : ∀ α, (B α).HasTemperateGrowth) (u : E → ℝ)
    (Z : E → V →L[ℂ] V)
    (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (hBB : ∀ x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L B α x = ((16 * u x : ℝ) : ℂ) • 1)
    (hskew : ∀ d x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L T α d =
      -∑ α, ContinuousLinearMap.adjoint (T α d) ∘L B α x)
    (hdiv : ∀ x, ∑ d, ∑ α, ContinuousLinearMap.adjoint (T α d) ∘L fderiv ℝ (B α) x (ed d) =
      (16 * Complex.I) • Z x) :
    (1 / 16 : ℝ) * ∑ α, ∫ x : E,
        ‖(-Complex.I / (Real.sqrt 2 : ℂ)) • ∑ d : ι, T α d (dpart d psi x) + B α x (psi x)‖ ^ 2 =
      ∫ x : E, ((1 / 2 : ℝ) * ∑ d : ι, ‖dpart d psi x‖ ^ 2 + u x * ‖psi x‖ ^ 2 +
        RCLike.re ⟪psi x, ((1 / Real.sqrt 2 : ℝ) : ℂ) • Z x (psi x)⟫_ℂ) := by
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
  -- Schwartz versions of the pieces
  let Ks (α : S) : 𝓢(E, V) := ∑ d : ι, cop (T α d) (dpart d psi)
  let Ps (α : S) : 𝓢(E, V) := opS (hB α) psi
  have hK (α : S) (x : E) : Ks α x = ∑ d : ι, T α d (dpart d psi x) := by simp [Ks]
  have hP (α : S) (x : E) : Ps α x = B α x (psi x) := rfl
  -- pointwise expansion of ⟪Q, Q⟫
  have hQ (α : S) (x : E) :
      (⟪c • Ks α x + Ps α x, c • Ks α x + Ps α x⟫_ℂ) =
        (1 / 2 : ℂ) * ⟪Ks α x, Ks α x⟫_ℂ +
          ((starRingEnd ℂ) c * ⟪Ks α x, Ps α x⟫_ℂ + c * ⟪Ps α x, Ks α x⟫_ℂ) +
          ⟪Ps α x, Ps α x⟫_ℂ := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    rw [← hcc]
    ring
  -- integrability
  have iKK (α : S) := inner_integrable (Ks α) (Ks α)
  have iKP (α : S) := inner_integrable (Ks α) (Ps α)
  have iPK (α : S) := inner_integrable (Ps α) (Ks α)
  have iPP (α : S) := inner_integrable (Ps α) (Ps α)
  have iQ (α : S) : Integrable (fun x : E => ⟪c • Ks α x + Ps α x, c • Ks α x + Ps α x⟫_ℂ) :=
    inner_integrable (c • Ks α + Ps α) (c • Ks α + Ps α)
  have iDAD (d e : ι) : Integrable (fun x : E => ⟪dpart d psi x, Aop T d e (dpart e psi x)⟫_ℂ) :=
    inner_integrable (dpart d psi) (cop (Aop T d e) (dpart e psi))
  have iTB (d : ι) (α : S) : Integrable (fun x : E => ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ) :=
    inner_integrable (cop (T α d) (dpart d psi)) (Ps α)
  have iDD (d : ι) := inner_integrable (dpart d psi) (dpart d psi)
  -- per-α integral of ⟪Q, Q⟫
  have hQi (α : S) : (∫ x : E, ⟪c • Ks α x + Ps α x, c • Ks α x + Ps α x⟫_ℂ) =
      (1 / 2 : ℂ) * (∫ x : E, ⟪Ks α x, Ks α x⟫_ℂ) +
        ((starRingEnd ℂ) c * (∫ x : E, ⟪Ks α x, Ps α x⟫_ℂ) +
          c * (starRingEnd ℂ) (∫ x : E, ⟪Ks α x, Ps α x⟫_ℂ)) + ∫ x : E, ⟪Ps α x, Ps α x⟫_ℂ := by
    simp_rw [hQ]
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, ← integral_conj]
    · simp_rw [inner_conj_symm]
    · exact (iKP α).const_mul _
    · exact (iPK α).const_mul _
    · exact (iKK α).const_mul _
    · exact ((iKP α).const_mul _).add ((iPK α).const_mul _)
    · exact ((iKK α).const_mul _).add (((iKP α).const_mul _).add ((iPK α).const_mul _))
    · exact iPP α
  -- the three sums
  have hKK : (∑ α, ∫ x : E, ⟪Ks α x, Ks α x⟫_ℂ) =
      ∑ d : ι, ∑ e : ι, ∫ x : E, ⟪dpart d psi x, Aop T d e (dpart e psi x)⟫_ℂ := by
    have hpt (x : E) : (∑ α, ⟪Ks α x, Ks α x⟫_ℂ) =
        ∑ d : ι, ∑ e : ι, ⟪dpart d psi x, Aop T d e (dpart e psi x)⟫_ℂ := by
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
  have hKP : (∑ α, ∫ x : E, ⟪Ks α x, Ps α x⟫_ℂ) =
      ∑ d : ι, ∑ α, ∫ x : E, ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ := by
    have hpt (α : S) (x : E) : ⟪Ks α x, Ps α x⟫_ℂ = ∑ d : ι, ⟪T α d (dpart d psi x), B α x (psi x)⟫_ℂ := by
      rw [hK, hP, sum_inner]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => integral_finsetSum _ fun d _ => iTB d α
  have hPP : (∑ α, ∫ x : E, ⟪Ps α x, Ps α x⟫_ℂ) = ∫ x : E, ((16 * u x : ℝ) : ℂ) * ⟪psi x, psi x⟫_ℂ := by
    rw [← integral_finsetSum _ fun α _ => iPP α]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => potential psi B u hBB x)
  -- integrability of the right-hand pieces
  have iU : Integrable (fun x : E => (u x : ℂ) * ⟪psi x, psi x⟫_ℂ) := by
    have h := (integrable_finsetSum Finset.univ fun α _ => iPP α).const_mul (1 / 16 : ℂ)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hP]
    rw [potential psi B u hBB x]
    push_cast
    ring
  have iZ : Integrable (fun x : E => ⟪psi x, Z x (psi x)⟫_ℂ) := by
    have h := (integrable_finsetSum Finset.univ fun d _ => inner_integrable psi (Kd psi T hB d)).const_mul
      (16 * Complex.I)⁻¹
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    have hz := congrArg (fun A : V →L[ℂ] V => A (psi x)) (hdiv x)
    simp at hz
    dsimp only
    rw [← inner_sum]
    simp_rw [Kd_apply]
    rw [hz, inner_smul_right, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]
  -- left side as a real part
  have hL (α : S) : (∫ x : E,
      ‖c • ∑ d : ι, T α d (dpart d psi x) + B α x (psi x)‖ ^ 2) =
        RCLike.re (∫ x : E, ⟪c • Ks α x + Ps α x, c • Ks α x + Ps α x⟫_ℂ) := by
    rw [← integral_re (iQ α)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hK, hP]
    exact norm_sq_eq_re_inner _
  have hR : (∫ x : E, ((1 / 2 : ℝ) * ∑ d : ι, ‖dpart d psi x‖ ^ 2 + u x * ‖psi x‖ ^ 2 +
      RCLike.re ⟪psi x, ((1 / Real.sqrt 2 : ℝ) : ℂ) • Z x (psi x)⟫_ℂ)) =
      RCLike.re ((1 / 2 : ℂ) * ∑ d : ι, (∫ x : E, ⟪dpart d psi x, dpart d psi x⟫_ℂ) +
        (∫ x : E, (u x : ℂ) * ⟪psi x, psi x⟫_ℂ) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ∫ x : E, ⟪psi x, Z x (psi x)⟫_ℂ) := by
    have iF : Integrable (fun x : E => (1 / 2 : ℂ) * ∑ d : ι, ⟪dpart d psi x, dpart d psi x⟫_ℂ +
        (u x : ℂ) * ⟪psi x, psi x⟫_ℂ + ((1 / Real.sqrt 2 : ℝ) : ℂ) * ⟪psi x, Z x (psi x)⟫_ℂ) :=
      (((integrable_finsetSum _ fun d _ => iDD d).const_mul _).add iU).add (iZ.const_mul _)
    have hF : (∫ x : E, (1 / 2 : ℂ) * ∑ d : ι, ⟪dpart d psi x, dpart d psi x⟫_ℂ +
        (u x : ℂ) * ⟪psi x, psi x⟫_ℂ + ((1 / Real.sqrt 2 : ℝ) : ℂ) * ⟪psi x, Z x (psi x)⟫_ℂ) =
        (1 / 2 : ℂ) * ∑ d : ι, (∫ x : E, ⟪dpart d psi x, dpart d psi x⟫_ℂ) +
          (∫ x : E, (u x : ℂ) * ⟪psi x, psi x⟫_ℂ) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ∫ x : E, ⟪psi x, Z x (psi x)⟫_ℂ := by
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun d _ => iDD d]
      · exact (integrable_finsetSum _ fun d _ => iDD d).const_mul _
      · exact iU
      · exact ((integrable_finsetSum _ fun d _ => iDD d).const_mul _).add iU
      · exact iZ.const_mul _
    rw [← hF, ← integral_re iF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [inner_smul_right, map_add, @norm_sq_eq_re_inner ℂ]
    simp
  have hcv : (starRingEnd ℂ) c = Complex.I / (Real.sqrt 2 : ℂ) := by
    rw [hc_def, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hu16 : (∫ x : E, ((16 * u x : ℝ) : ℂ) * ⟪psi x, psi x⟫_ℂ) =
      16 * ∫ x : E, (u x : ℂ) * ⟪psi x, psi x⟫_ℂ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    push_cast
    ring
  have hx := cross psi T B hB Z hskew hdiv
  have key : (∑ α, ∫ x : E, ⟪c • Ks α x + Ps α x, c • Ks α x + Ps α x⟫_ℂ) =
      16 * ((1 / 2 : ℂ) * ∑ d : ι, (∫ x : E, ⟪dpart d psi x, dpart d psi x⟫_ℂ) +
        (∫ x : E, (u x : ℂ) * ⟪psi x, psi x⟫_ℂ) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ∫ x : E, ⟪psi x, Z x (psi x)⟫_ℂ) := by
    simp_rw [hQi]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, hKK, hKP, hPP, kinetic psi T hT, hu16, hcv]
    rw [hc_def]
    push_cast
    linear_combination (Complex.I / (Real.sqrt 2 : ℂ)) * hx +
      (-16 * (∫ x : E, ⟪psi x, Z x (psi x)⟫_ℂ) / (Real.sqrt 2 : ℂ)) * Complex.I_sq
  rw [hR]
  simp_rw [hL]
  rw [← map_sum, key]
  simp

end Main

#print axioms kinetic
#print axioms potential
#print axioms cross
#print axioms charge_ibp

end FCP.BFSSFixed52ChargeIBP
