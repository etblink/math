import ParitySplit

/-! One scalar profile times a polynomial: two of the seven families drop out.

For `ψ = F • P`, with one real Schwartz profile `F` and a field `P : E → V` of temperate growth:

* `rp_Bt_self`: `Re⟪p, B_e(x) p⟫ = 0`, because `A_de − 16 δ_de` is skew-adjoint. Hence `∇F` never
  meets the first-order weight correction: the `t` family vanishes pointwise.
* `div_e`: integration by parts moves the cross term `F ∇F · ∇‖P‖²` onto `‖P‖²`: the `ν` family is
  replaced by the mass family with the profile factor `‖x‖² F ΔF + 2 F x·∇F`.

The result (`block`) is

  `∫ K ψ ψ = ∫ F² (½‖x‖² Σ‖∂_e P‖² + ‖x‖² u ‖P‖² − (1/16) Σ_e Re⟪P, B_e ∂_e P⟫)`
  `             − ½ ‖P‖² (‖x‖² F ΔF + 2 F x·∇F)`,

so a block needs only the mass, derivative (`τ`) and `β` contractions. -/

set_option linter.unusedSectionVars false

namespace FCP.ReducedTrial

open MeasureTheory SchwartzMap
open FCP.BFSSFixed52ChargeIBP FCP.BFSSFixed52ChargeIBPWeighted FCP.BFSSFixed52ChargeIBPWeightS
open scoped InnerProductSpace LineDeriv

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

local notation "E" => EuclideanSpace ℝ ι

variable {S : Type*} [Fintype S] (T : S → ι → V →L[ℂ] V)

theorem Aop_adjoint (d e : ι) : ContinuousLinearMap.adjoint (Aop T d e) = Aop T e d := by
  simp [Aop, ContinuousLinearMap.adjoint_comp]

theorem rp_Aop_self (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (d e : ι) (p : V) : rp p (Aop T d e p) = if d = e then 16 * rp p p else 0 := by
  have h1 : rp p (Aop T e d p) = rp p (Aop T d e p) := by
    rw [← Aop_adjoint T d e, rp, ContinuousLinearMap.adjoint_inner_right]
    exact rp_comm _ _
  have h2 := congrArg (fun A : V →L[ℂ] V => rp p (A p)) (hT d e)
  simp only [add_apply, rp_add_right, h1] at h2
  by_cases h : d = e
  · simp only [ite_eq_left h] at h2 ⊢
    have h3 : rp p (((32 : ℂ) • (1 : V →L[ℂ] V)) p) = 32 * rp p p := by
      have : ((32 : ℂ) • (1 : V →L[ℂ] V)) p = (32 : ℝ) • p := by
        rw [← Complex.coe_smul]; norm_num
      rw [this, rp_smul_right]
    linarith
  · simp only [ite_eq_right h] at h2 ⊢
    have h3 : rp p ((0 : V →L[ℂ] V) p) = 0 := by simp [rp]
    linarith

/-- The first-order weight correction is skew: `Re⟪p, B_e(x) p⟫ = 0`. -/
theorem rp_Bt_self (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (x : E) (e : ι) (p : V) : rp p (Bt T x e p) = 0 := by
  rw [Bt_rp]
  simp only [rp_Aop_self T hT, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-! ### The product `F • P` -/

/-- `F • P` as a Schwartz function. -/
def fp (F : 𝓢(E, ℝ)) {P : E → V} (hP : P.HasTemperateGrowth) : 𝓢(E, V) :=
  bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V) hP F

theorem fp_apply (F : 𝓢(E, ℝ)) {P : E → V} (hP : P.HasTemperateGrowth) (x : E) :
    fp F hP x = F x • P x := rfl

/-- Partial derivative of the profile. -/
def dF (F : 𝓢(E, ℝ)) (e : ι) : 𝓢(E, ℝ) := ∂_{ed e} F

/-- Partial derivative of the polynomial factor. -/
def dP (P : E → V) (e : ι) (x : E) : V := fderiv ℝ P x (ed e)

theorem dpart_fp (F : 𝓢(E, ℝ)) {P : E → V} (hP : P.HasTemperateGrowth) (e : ι) (x : E) :
    dpart e (fp F hP) x = dF F e x • P x + F x • dP P e x := by
  have hd : DifferentiableAt ℝ P x := (hP.1.differentiable (by simp)).differentiableAt
  rw [dpart_apply]
  change fderiv ℝ (fun y => F y • P y) x (ed e) = _
  rw [((F.hasFDerivAt x).fun_smul hd.hasFDerivAt).fderiv, dF, lineDerivOp_apply_eq_fderiv, add_comm]
  rfl

/-- `‖P‖²`. -/
def nq (P : E → V) (x : E) : ℝ := rp (P x) (P x)

theorem nq_growth {P : E → V} (hP : P.HasTemperateGrowth) : (nq P).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_re.comp (innerL.bilinear_hasTemperateGrowth hP hP)

theorem nq_fderiv {P : E → V} (hP : P.HasTemperateGrowth) (e : ι) (x : E) :
    fderiv ℝ (nq P) x (ed e) = 2 * rp (P x) (dP P e x) := by
  have hd : HasFDerivAt P (fderiv ℝ P x) x :=
    (hP.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h := (Complex.reCLM.hasFDerivAt.comp x (innerL.hasFDerivAt_of_bilinear hd hd)).fderiv
  have h' := congrArg (fun L : E →L[ℝ] ℝ => L (ed e)) h
  refine h'.trans ?_
  change (⟪P x, dP P e x⟫_ℂ + ⟪dP P e x, P x⟫_ℂ).re = _
  rw [Complex.add_re]
  change rp (P x) (dP P e x) + rp (dP P e x) (P x) = _
  rw [rp_comm (dP P e x)]
  ring

/-- Weight times profile: `‖x‖² ‖P‖² F`. -/
def hF (F : 𝓢(E, ℝ)) {P : E → V} (hP : P.HasTemperateGrowth) : 𝓢(E, ℝ) :=
  bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) (normsq_tg.mul (nq_growth hP)) F

theorem hF_apply (F : 𝓢(E, ℝ)) {P : E → V} (hP : P.HasTemperateGrowth) (x : E) :
    hF F hP x = F x * (‖x‖ ^ 2 * nq P x) := rfl

theorem hF_deriv (F : 𝓢(E, ℝ)) {P : E → V} (hP : P.HasTemperateGrowth) (e : ι) (x : E) :
    (∂_{ed e} (hF F hP) : 𝓢(E, ℝ)) x = dF F e x * (‖x‖ ^ 2 * nq P x) +
      F x * (2 * x e * nq P x + ‖x‖ ^ 2 * (2 * rp (P x) (dP P e x))) := by
  have h1 : HasFDerivAt (nq P) (fderiv ℝ (nq P) x) x :=
    ((nq_growth hP).1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (fderiv ℝ (fun y : E => ‖y‖ ^ 2) x) x :=
    (normsq_tg.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  rw [lineDerivOp_apply_eq_fderiv]
  have h0 : HasFDerivAt (hF F hP) _ x := (F.hasFDerivAt x).mul (h2.mul h1)
  rw [h0.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, nq_fderiv hP, Pi.mul_apply]
  have h3 := dW_normsq e x
  rw [dW] at h3
  rw [h3, dF, lineDerivOp_apply_eq_fderiv]
  ring

/-- The two sides of the integration by parts in direction `e`. -/
def Le (F : 𝓢(E, ℝ)) (P : E → V) (e : ι) (x : E) : ℝ :=
  ‖x‖ ^ 2 * (dF F e x ^ 2 * nq P x + 2 * (F x * dF F e x * rp (P x) (dP P e x)))

def Re (F : 𝓢(E, ℝ)) (P : E → V) (e : ι) (x : E) : ℝ :=
  nq P x * (‖x‖ ^ 2 * (F x * dF (dF F e) e x) + 2 * (F x * (x e * dF F e x)))

theorem mul_int (f g : 𝓢(E, ℝ)) : Integrable fun x => f x * g x :=
  (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) g.hasTemperateGrowth f).integrable

/-- **The `ν` family is eliminated**: `∫ (L_e + R_e) = 0`, with an integrable integrand. -/
theorem div_e (F : 𝓢(E, ℝ)) {P : E → V} (hP : P.HasTemperateGrowth) (e : ι) :
    Integrable (fun x => Le F P e x + Re F P e x) ∧ ∫ x, (Le F P e x + Re F P e x) = 0 := by
  have h := integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) (𝕜 := ℝ) (hF F hP) (dF F e) (ed e)
  have i1 := mul_int (hF F hP) (∂_{ed e} (dF F e))
  have i2 := mul_int (∂_{ed e} (hF F hP)) (dF F e)
  have hp (x : E) : hF F hP x * (∂_{ed e} (dF F e) : 𝓢(E, ℝ)) x +
      (∂_{ed e} (hF F hP) : 𝓢(E, ℝ)) x * dF F e x = Le F P e x + Re F P e x := by
    rw [hF_deriv, hF_apply, Le, Re]
    change _ * dF (dF F e) e x + _ = _
    ring
  refine ⟨(i1.add i2).congr (Filter.Eventually.of_forall hp), ?_⟩
  rw [← integral_congr_ae (Filter.Eventually.of_forall hp), integral_add i1 i2, h]
  ring

/-! ### The block identity -/

/-- The polynomial part of a block. -/
def polyK (u : E → ℝ) (P : E → V) (x : E) : ℝ :=
  ‖x‖ ^ 2 * ((1 / 2) * ∑ e : ι, rp (dP P e x) (dP P e x)) + ‖x‖ ^ 2 * u x * nq P x -
    (1 / 16) * ∑ e : ι, rp (P x) (Bt T x e (dP P e x))

/-- The profile factor that replaces the `ν` family: `‖x‖² F ΔF + 2 F x·∇F`. -/
def lap (F : 𝓢(E, ℝ)) (x : E) : ℝ :=
  ‖x‖ ^ 2 * (F x * ∑ e : ι, dF (dF F e) e x) + 2 * (F x * ∑ e : ι, x e * dF F e x)

theorem K_point (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (u : E → ℝ) (F : 𝓢(E, ℝ)) {P : E → V} (hP : P.HasTemperateGrowth) (x : E) :
    K T u (fp F hP) (fp F hP) x =
      (F x ^ 2 * polyK T u P x - (1 / 2) * (nq P x * lap F x)) +
        (1 / 2) * ∑ e : ι, (Le F P e x + Re F P e x) := by
  have h1 (e : ι) : rp (dpart e (fp F hP) x) (dpart e (fp F hP) x) = dF F e x ^ 2 * nq P x +
      2 * (F x * dF F e x * rp (P x) (dP P e x)) + F x ^ 2 * rp (dP P e x) (dP P e x) := by
    rw [dpart_fp]
    simp only [rp_add_left, rp_add_right, rp_smul_left, rp_smul_right, nq]
    rw [rp_comm (dP P e x) (P x)]
    ring
  have h2 (e : ι) : rp (fp F hP x) (Bt T x e (dpart e (fp F hP) x)) =
      F x ^ 2 * rp (P x) (Bt T x e (dP P e x)) := by
    rw [dpart_fp, fp_apply, map_add, ← Complex.coe_smul (dF F e x), ← Complex.coe_smul (F x) (dP P e x),
      map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
    simp only [rp_add_right, rp_smul_left, rp_smul_right, rp_Bt_self T hT]
    ring
  have h3 : rp (fp F hP x) (fp F hP x) = F x ^ 2 * nq P x := by
    rw [fp_apply, rp_smul_left, rp_smul_right, nq]; ring
  have h4 : ∑ e : ι, (Le F P e x + Re F P e x) =
      ‖x‖ ^ 2 * (∑ e : ι, (dF F e x ^ 2 * nq P x + 2 * (F x * dF F e x * rp (P x) (dP P e x)))) +
        nq P x * lap F x := by
    simp only [Le, Re, lap, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [K, h4]
  simp only [h1, h2, h3, polyK, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Block identity**: no `t` and no `ν` contraction. -/
theorem block (B : S → E → V →L[ℂ] V) (hB : ∀ α, (B α).HasTemperateGrowth) (u : E → ℝ)
    (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (hBB : ∀ x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L B α x = ((16 * u x : ℝ) : ℂ) • 1)
    (F : 𝓢(E, ℝ)) {P : E → V} (hP : P.HasTemperateGrowth) :
    Integrable (fun x => F x ^ 2 * polyK T u P x - (1 / 2) * (nq P x * lap F x)) ∧
    ∫ x, K T u (fp F hP) (fp F hP) x =
      ∫ x, (F x ^ 2 * polyK T u P x - (1 / 2) * (nq P x * lap F x)) := by
  have i1 := K_int T B hB u hBB (fp F hP) (fp F hP)
  have i2 : Integrable fun x => (1 / 2 : ℝ) * ∑ e : ι, (Le F P e x + Re F P e x) :=
    (integrable_finsetSum _ fun e _ => (div_e F hP e).1).const_mul _
  have z : (∫ x, (1 / 2 : ℝ) * ∑ e : ι, (Le F P e x + Re F P e x)) = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun e _ => (div_e F hP e).1]
    simp only [(div_e F hP _).2, Finset.sum_const_zero, mul_zero]
  have hq (x : E) : F x ^ 2 * polyK T u P x - (1 / 2) * (nq P x * lap F x) =
      K T u (fp F hP) (fp F hP) x - (1 / 2) * ∑ e : ι, (Le F P e x + Re F P e x) := by
    rw [K_point T hT u F hP x]; ring
  refine ⟨(i1.sub i2).congr (Filter.Eventually.of_forall fun x => (hq x).symm), ?_⟩
  simp only [hq]
  rw [integral_sub i1 i2, z, sub_zero]

end

#print axioms block

end FCP.ReducedTrial
