import LiteralGenerators
import RadialGram

/-! LOCAL CANDIDATE, not qualified. Gram functions of the powers of the field, for any Majorana family.

`yv T x = (1/√2) Σ_p x_p K_p`, `P₁ = yv v`, `P₂ = yv P₁`, `P₃ = yv P₂`, on `EuclideanSpace ℝ (Fin 9 × Fin 3)`.
`v` is a unit vector killed by the generators and `a₄ = ‖P₂(e₈₀)‖²`. The contractions are the ones of the
reduced trial: `gM` (mass), `gT` (`τ`), `gB` (first-order weight correction). `T` stays symbolic. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.FieldPackage
noncomputable section
open Finset FCP.CarBilinear FCP.ColourSpin FCP.CasimirAlgebra FCP.SeedAction FCP.DiagonalForm FCP.QuarticForm FCP.ReducedTrial FCP.GramAction FCP.LiteralGenerators
open FCP.BFSSFixed52ChargeIBP
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

local notation "E" => EuclideanSpace ℝ (Fin 9 × Fin 3)

/-- `K_p` as a bounded operator. -/
def KC (T : Idx → V →L[ℂ] V) (p : Fin 9 × Fin 3) : V →L[ℂ] V := Complex.I • ∑ x, ∑ y, Mk p x y • (T x ∘L T y)

theorem KC_apply (T : Idx → V →L[ℂ] V) (p) (w : V) : KC T p w = K (lin T) p w := by
  change _ = Kv T p w
  rw [Kv_eq]; unfold KC Dv
  simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]

/-- The field. -/
def yv (T : Idx → V →L[ℂ] V) (x : E) (w : V) : V := (1 / Real.sqrt 2) • ∑ p, x p • KC T p w

theorem yv_H (T : Idx → V →L[ℂ] V) (x : E) (w : V) : yv T x w = (1 / Real.sqrt 2) • H (K (lin T)) x.ofLp w := by
  unfold yv; rw [H_apply]; simp only [KC_apply]

theorem half : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem KC_real (T : Idx → V →L[ℂ] V) (p) (r : ℝ) (w : V) : KC T p (r • w) = r • KC T p w := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

theorem yv_real (T : Idx → V →L[ℂ] V) (x : E) (r : ℝ) (w : V) : yv T x (r • w) = r • yv T x w := by
  rw [yv_H, yv_H, H_smul, smul_comm]

def P₁ (T : Idx → V →L[ℂ] V) (v : V) (x : E) : V := yv T x v
def P₂ (T : Idx → V →L[ℂ] V) (v : V) (x : E) : V := yv T x (P₁ T v x)
def P₃ (T : Idx → V →L[ℂ] V) (v : V) (x : E) : V := yv T x (P₂ T v x)

theorem P₂_H (T : Idx → V →L[ℂ] V) (v : V) (x : E) : P₂ T v x = (1 / 2 : ℝ) • H (K (lin T)) x.ofLp (H (K (lin T)) x.ofLp v) := by
  unfold P₂ P₁; rw [yv_H, yv_H, H_smul, smul_smul, half]

/-! ### Regularity and derivatives -/

theorem step_growth (T : Idx → V →L[ℂ] V) {P : E → V} (h : P.HasTemperateGrowth) : (fun x => yv T x (P x)).HasTemperateGrowth := by
  unfold yv
  have k (p : Fin 9 × Fin 3) : (fun x : E => KC T p (P x)).HasTemperateGrowth :=
    ((KC T p).restrictScalars ℝ).hasTemperateGrowth.comp h
  have c (p : Fin 9 × Fin 3) : (fun x : E => x p).HasTemperateGrowth :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 9 × Fin 3) p).hasTemperateGrowth
  exact (Function.HasTemperateGrowth.const _).smul (Function.HasTemperateGrowth.sum fun p _ => (c p).smul (k p))

theorem P₁_growth (T : Idx → V →L[ℂ] V) (v : V) : (P₁ T v).HasTemperateGrowth := step_growth T (Function.HasTemperateGrowth.const v)
theorem P₂_growth (T : Idx → V →L[ℂ] V) (v : V) : (P₂ T v).HasTemperateGrowth := step_growth T (P₁_growth T v)
theorem P₃_growth (T : Idx → V →L[ℂ] V) (v : V) : (P₃ T v).HasTemperateGrowth := step_growth T (P₂_growth T v)

theorem dP_step (T : Idx → V →L[ℂ] V) {P : E → V} (h : P.HasTemperateGrowth) (e : Fin 9 × Fin 3) (x : E) :
    dP (fun y => yv T y (P y)) e x = (1 / Real.sqrt 2) • KC T e (P x) + yv T x (dP P e x) := by
  have hp : HasFDerivAt P (fderiv ℝ P x) x := (h.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have k (p : Fin 9 × Fin 3) : HasFDerivAt (fun y : E => KC T p (P y)) (((KC T p).restrictScalars ℝ).comp (fderiv ℝ P x)) x :=
    ((KC T p).restrictScalars ℝ).hasFDerivAt.comp x hp
  have c (p : Fin 9 × Fin 3) : HasFDerivAt (fun y : E => y p) (EuclideanSpace.proj (𝕜 := ℝ) p : E →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 9 × Fin 3) p).hasFDerivAt
  have d := (HasFDerivAt.fun_sum fun p (_ : p ∈ (univ : Finset (Fin 9 × Fin 3))) => (c p).fun_smul (k p)).const_smul (1 / Real.sqrt 2)
  have d' : HasFDerivAt (fun y => yv T y (P y)) _ x := d
  rw [dP, d'.fderiv]
  simp only [_root_.smul_apply, _root_.sum_apply, _root_.add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, sum_add_distrib]
  have s : ∑ p, (EuclideanSpace.proj (𝕜 := ℝ) p : E →L[ℝ] ℝ) (ed e) • KC T p (P x) = KC T e (P x) := by
    have pe (p : Fin 9 × Fin 3) : (EuclideanSpace.proj (𝕜 := ℝ) p : E →L[ℝ] ℝ) (ed e) = if p = e then 1 else 0 := by simp [ed]
    simp only [pe, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  rw [s, add_comm, smul_add]; rfl

theorem dP₁ (T : Idx → V →L[ℂ] V) (v : V) (e) (x : E) : dP (P₁ T v) e x = (1 / Real.sqrt 2) • K (lin T) e v := by
  have h := dP_step T (P := fun _ => v) (Function.HasTemperateGrowth.const v) e x
  have z : dP (fun _ : E => v) e x = 0 := by unfold dP; rw [fderiv_const_apply]; rfl
  rw [z, KC_apply] at h
  have y0 : yv T x (0 : V) = 0 := by rw [yv_H, map_zero, smul_zero]
  rw [y0, add_zero] at h
  exact h

theorem dP₂ (T : Idx → V →L[ℂ] V) (v : V) (e) (x : E) : dP (P₂ T v) e x =
    (1 / 2 : ℝ) • (K (lin T) e (H (K (lin T)) x.ofLp v) + H (K (lin T)) x.ofLp (K (lin T) e v)) := by
  refine (dP_step T (P₁_growth T v) e x).trans ?_
  rw [dP₁, KC_apply, yv_H, H_smul]; unfold P₁
  rw [yv_H, FieldForms.k_real, smul_smul, smul_smul, half, smul_add]

theorem dP₃ (T : Idx → V →L[ℂ] V) (v : V) (e) (x : E) : dP (P₃ T v) e x = (1 / Real.sqrt 2 * (1 / 2)) •
    (K (lin T) e (H (K (lin T)) x.ofLp (H (K (lin T)) x.ofLp v)) + H (K (lin T)) x.ofLp (K (lin T) e (H (K (lin T)) x.ofLp v)) +
      H (K (lin T)) x.ofLp (H (K (lin T)) x.ofLp (K (lin T) e v))) := by
  refine (dP_step T (P₂_growth T v) e x).trans ?_
  rw [dP₂, KC_apply, yv_H, H_smul, P₂_H, FieldForms.k_real, smul_smul, smul_smul, map_add]; module

/-! ### The Gram functions -/
section Forms
variable {T : Idx → V →L[ℂ] V} (hT : Maj T) {v : V} (hS : ∀ i j, Sv T i j v = 0) (hC : ∀ a, Cv T a v = 0) (hv : ‖v‖ = 1)

theorem ss_norm (x : E) : ss x.ofLp = ‖x‖ ^ 2 := by unfold ss; rw [← sum_sq]; simp only [pow_two]

/-- The literal second invariant. -/
def inU (x : E) : ℝ := uu x.ofLp

/-- The anchor point `e₈₀`. -/
def anc : E := EuclideanSpace.single (8, 0) 1

include hT hS hC hv

theorem m11 (x y : E) : rp (P₁ T v x) (P₁ T v y) = 80 / 3 * ∑ p, x p * y p := by
  unfold P₁; rw [yv_H, yv_H, rp_smul_left, rp_smul_right, FieldForms.mass11 (car_lin hT.car) (sym_lin hT.adj) hS hC, hv, ← mul_assoc, half]; ring

theorem n11 (x : E) : rp (P₁ T v x) (P₁ T v x) = 80 / 3 * ‖x‖ ^ 2 := by rw [m11 hT hS hC hv, sum_sq]

/-- **The quartic mass form**, for the anchor value `a₄`: `a₄ s² + β u`, `116 a₄ + 32 β = 638720/3`. -/
theorem m22 (x : E) : rp (P₂ T v x) (P₂ T v x) = ‖P₂ T v anc‖ ^ 2 * (‖x‖ ^ 2) ^ 2 + (19960 / 3 - 29 / 8 * ‖P₂ T v anc‖ ^ 2) * inU x := by
  obtain ⟨β, hβ, h⟩ := FieldForms.quart_value (car_lin hT.car) (sym_lin hT.adj) hS hC
  have e (x : E) : rp (P₂ T v x) (P₂ T v x) = 1 / 4 * quart (K (lin T)) v x.ofLp := by
    rw [P₂_H, rp_smul_left, rp_smul_right, rp_self]; unfold quart; ring
  have a : ‖P₂ T v anc‖ ^ 2 = 1 / 4 * ‖K (lin T) (8, 0) (K (lin T) (8, 0) v)‖ ^ 2 := by
    rw [← rp_self, e]; unfold quart
    have (w : V) : H (K (lin T)) anc.ofLp w = K (lin T) (8, 0) w := by
      rw [H_apply]
      have : ∀ p, anc.ofLp p = if p = (8, 0) then (1 : ℝ) else 0 := fun p => by simp [anc]
      simp only [this, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
    rw [this, this]
  rw [hv] at hβ
  rw [e, h, ss_norm, a]; unfold inU
  linear_combination (1 / 128 * uu x.ofLp) * hβ

/-- Mass between degrees one and three. -/
theorem m13 (x : E) : rp (P₁ T v x) (P₃ T v x) = rp (P₂ T v x) (P₂ T v x) := by
  have s := sym_lin hT.adj
  have y (a b : V) : rp a (yv T x b) = rp (yv T x a) b := by
    rw [yv_H, yv_H, rp_smul_left, rp_smul_right, FieldForms.rp_sym (H_sym s x.ofLp)]
  unfold P₃; rw [y]; rfl

theorem t22 (x : E) : gT (P₂ T v) (P₂ T v) x = 204160 / 3 * ‖x‖ ^ 2 := by
  unfold gT
  have h := FieldForms.tau22 (car_lin hT.car) (sym_lin hT.adj) hS hC x.ofLp
  have e1 (a : V) : rp ((1 / 2 : ℝ) • a) ((1 / 2 : ℝ) • a) = 1 / 4 * ‖a‖ ^ 2 := by rw [rp_smul_left, rp_smul_right, rp_self]; ring
  simp only [dP₂, e1]
  rw [← mul_sum, h, hv, ss_norm]; ring

theorem t13 (x : E) : gT (P₁ T v) (P₃ T v) x = 159680 / 3 * ‖x‖ ^ 2 := by
  unfold gT
  have h := FieldForms.tau13 (car_lin hT.car) (sym_lin hT.adj) hS hC x.ofLp
  simp only [dP₁, dP₃, rp_smul_left, rp_smul_right]
  rw [← mul_sum, ← mul_sum, h, hv, ss_norm]
  linear_combination (1 / 2 * (3992 * (160 / 3 * 1 ^ 2) * ‖x‖ ^ 2)) * half

theorem g_e (e) (x : E) : rp (dP (P₁ T v) e x) (dP (P₁ T v) e x) = 80 / 3 := by
  have := m11 hT hS hC hv (EuclideanSpace.single e 1) (EuclideanSpace.single e 1)
  have k : P₁ T v (EuclideanSpace.single e 1) = dP (P₁ T v) e x := by
    rw [dP₁]; unfold P₁ yv
    have : ∀ p, (EuclideanSpace.single e 1 : E) p = if p = e then (1 : ℝ) else 0 := fun p => by simp
    simp only [this, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, KC_apply]
  rw [k] at this
  rw [this]; simp

/-- `τ` between `P₁` and `s P₁`. -/
theorem t1s (x : E) : gT (P₁ T v) (rad 1 (P₁ T v)) x = 2320 / 3 * ‖x‖ ^ 2 := by
  have hom (t : ℝ) (x : E) : P₁ T v (t • x) = t ^ 1 • P₁ T v x := by
    unfold P₁ yv; rw [pow_one, smul_comm t (1 / Real.sqrt 2)]
    refine congrArg _ ?_
    rw [smul_sum]; exact sum_congr rfl fun p _ => mul_smul t (x p) (KC T p v)
  have eu := euler (P₁_growth T v) hom x
  unfold gT
  have a (e) : rp (dP (P₁ T v) e x) (dP (rad 1 (P₁ T v)) e x) = 2 * rp (x e • dP (P₁ T v) e x) (P₁ T v x) + ‖x‖ ^ 2 * (80 / 3) := by
    rw [dP_rad 1 (P₁_growth T v), rp_add_right, rp_smul_right, rp_smul_right, rp_smul_left, g_e hT hS hC hv]
    unfold ar; norm_num; ring
  simp only [a, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [← FieldForms.rp_sum_left, eu, rp_smul_left, n11 hT hS hC hv, nsmul_eq_mul]; push_cast; ring

end Forms

/-! ### The Ward identity -/

/-- The first-order weight correction of a charge family whose products are the CAR bilinears `2 θᵀF_pqθ`. -/
theorem ward_gB {S : Type*} [Fintype S] {T : Idx → V →L[ℂ] V} (hT : Maj T) {v : V} (hS : ∀ i j, Sv T i j v = 0) (hC : ∀ a, Cv T a v = 0)
    {U : S → (Fin 9 × Fin 3) → V →L[ℂ] V} (hU : ∀ d e w, Aop U d e w = (2 : ℂ) • Dv T (F d e) w) (p : E → V) (x : E) :
    gB U p (P₁ T v) x = -16 * gM p (P₁ T v) x := by
  have h := FieldForms.ward_field (car_lin hT.car) (sym_lin hT.adj) hS hC x.ofLp
  have b (e) : Bt U x e (dP (P₁ T v) e x) = (1 / Real.sqrt 2) • ∑ d, x d • Bpq (lin T) d e (K (lin T) e v) := by
    rw [dP₁, ← Complex.coe_smul (1 / Real.sqrt 2), map_smul, Complex.coe_smul]; congr 1
    unfold Bt
    rw [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply]
    have q (d) : x d • Bpq (lin T) d e (K (lin T) e v) = (x d : ℂ) • Aop U d e (K (lin T) e v) - (if d = e then ((16 * x e : ℝ) : ℂ) • K (lin T) e v else 0) := by
      unfold Bpq; rw [LinearMap.sub_apply, LinearMap.smul_apply, D_lin, hU, LinearMap.smul_apply, ← Complex.coe_smul (x d), smul_sub]
      refine congrArg₂ _ rfl ?_
      split_ifs with hd
      · subst hd; rw [Module.End.one_apply, smul_smul]; congr 1; push_cast; ring
      · rw [zero_smul, smul_zero]
    simp only [q, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, _root_.smul_apply]; rfl
  unfold gB gM
  simp only [b]
  rw [← rp_sum_right, ← smul_sum, sum_comm]
  simp only [← smul_sum]
  rw [h, rp_smul_right, rp_smul_right]
  unfold P₁; rw [yv_H, rp_smul_right]; ring

#print axioms m22
#print axioms m13
#print axioms t22
#print axioms t13
#print axioms t1s
#print axioms ward_gB

end
end FCP.FieldPackage
