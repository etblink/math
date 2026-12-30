import LeftSum
import CoreShape

/-! LOCAL CANDIDATE, not qualified. Inner products of the literal cores at integer diagonal points, as integer sums.

`cA f X` is the integer array of the family: the seed, `phiV X`, `h3V X`. **`cform_point`**:
`Re ⟪core f p, core g q⟫ = √2^(p+q) κ_f κ_g Σ_k Σ_j (Z^p cA f)_j (Z^q cA g)_j / 8072064` at the point with entries `X` at
`(8,0), (7,1), (0,2)`; `κ_S = 1`, `κ_Φ = 8/√2`, `κ_H = -416/(55 √2)`. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.BlockArrays
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.DigitArrays FCP.ColourSpin FCP.RowSwap FCP.LiteralGenerators FCP.FieldPackage FCP.TensorTree FCP.SeedTensor
open FCP.TriangleGauge (sp)
open FCP.SeedMoments (pt)
open FCP.CoreShape (cform)
open Finset
open scoped InnerProductSpace

/-- The integer array of a family. -/
def cA (f : Family) (X : Fin 3 → ℤ) : ℕ → ℕ → ℤ := match f with | .S => seedV | .Phi => phiV X seedV | .H3 => h3V X
def κF (f : Family) : ℝ := match f with | .S => 1 | .Phi => 8 / Real.sqrt 2 | .H3 => -(416 / (55 * Real.sqrt 2))
/-- `Z^p` on arrays. -/
def zp (X : Fin 3 → ℤ) (p k : ℕ) (v : ℕ → ℤ) : ℕ → ℤ := (opT (zL X) k)^[p] v
/-- The integer Gram sum. -/
def Gs (f g : Family) (X : Fin 3 → ℤ) (p q : ℕ) : ℤ := ∑ k ∈ range 7, dsum k (zp X p k (cA f X k)) (zp X q k (cA g X k))

section Gen
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {T : Idx → V →L[ℂ] V} {Kf : Fin 3 → Fin 9 → V →L[ℂ] V} {B : ℕ → ℕ → V}

theorem y_pow (h : Arr (fun a y => Kf a (sp y)) B) (X : Fin 3 → ℤ) (x : TrialCoordinates) (hx : ∀ i a, x i a = if i = sp a then (X a : ℝ) else 0) (r : ℝ) (v : ℕ → ℕ → ℤ) : ∀ p : ℕ,
    (coreY (fun a i => (Kf a i).restrictScalars ℝ) x ^ p) (exV B (fun _ => (r : ℂ)) v) = exV B (fun _ => ((Real.sqrt 2 ^ p * r : ℝ) : ℂ)) fun k => zp X p k (v k)
  | 0 => by rw [pow_zero, pow_zero, one_mul]; rfl
  | p + 1 => by
    have hz (w : V) : coreZ (fun a i => (Kf a i).restrictScalars ℝ) x w = lcK (fun a y => Kf a (sp y)) (zL X) w := by
      unfold coreZ lcK zL
      rw [_root_.sum_apply]
      simp only [_root_.sum_apply, _root_.smul_apply, hx, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, Fin.sum_univ_three, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, add_assoc]
      rfl
    rw [pow_succ', mul_apply_eq_comp, y_pow h X x hx r v p]
    unfold coreY
    rw [_root_.smul_apply, hz, z_act h X, ← Complex.coe_smul, exV_scale]
    have s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have t : 1 / Real.sqrt 2 * 2 = Real.sqrt 2 := by
      have : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; rw [pow_two, s]
    refine exV_congr B (fun k _ => ?_) fun k _ => ?_
    · rw [show ((1 / Real.sqrt 2 : ℝ) : ℂ) * (2 * ((Real.sqrt 2 ^ p * r : ℝ) : ℂ)) = (((1 / Real.sqrt 2 * 2) * (Real.sqrt 2 ^ p * r) : ℝ) : ℂ) by push_cast; ring, t]
      congr 1; ring
    · unfold zp; rw [Function.iterate_succ_apply']

theorem fam_S {R : Type*} [Ring R] [Algebra ℝ R] (K : TrialColor → SpaceIndex → R) (p : ℕ) (x : TrialCoordinates) : familyOperator K .S p x = coreY K x ^ p * 1 := rfl
theorem fam_Phi {R : Type*} [Ring R] [Algebra ℝ R] (K : TrialColor → SpaceIndex → R) (p : ℕ) (x : TrialCoordinates) : familyOperator K .Phi p x = coreY K x ^ p * phiOperator K x := rfl
theorem fam_H3 {R : Type*} [Ring R] [Algebra ℝ R] (K : TrialColor → SpaceIndex → R) (p : ℕ) (x : TrialCoordinates) : familyOperator K .H3 p x = coreY K x ^ p * h3Operator K x := rfl
theorem h3_core {K : Fin 3 → Fin 3 → V →L[ℂ] V} (h : Arr K B) (hK : ∀ a y u, Kv T (sp y, a) u = K a y u) (hT : Maj T)
    (hB : ∀ k < 7, ∀ k' < 7, ∀ i < DD (nn k), ∀ j < DD (nn k'), ⟪B k i, B k' j⟫_ℂ = if k = k' ∧ i = j then 1 else 0) (hF : Full T (exV B (fun _ => 1) seedV))
    (X : Fin 3 → ℤ) (x : TrialCoordinates) (hx : ∀ i a, x i a = if i = sp a then (X a : ℝ) else 0) (Kr : TrialColor → SpaceIndex → V →L[ℝ] V) (hr : ∀ a i u, Kr a i u = Kv T (i, a) u) :
    h3Operator Kr x (exV B (fun _ => 1) seedV) = exV B (fun _ => ((-(416 / (55 * Real.sqrt 2)) : ℝ) : ℂ)) (h3V X) := by
  have z : gv B f₀ z1 (.b 0) = exV B (fun _ => 1) seedV := exV_congr B (fun _ _ => by unfold cz z1; push_cast; ring) fun _ _ => rfl
  have t := h3_array h hK hB hT (by rw [z]; exact hF) X x hx Kr hr
  rw [z] at t; exact t
theorem one_clm (w : V) : (1 : V →L[ℝ] V) w = w := rfl
theorem core_gen (h : Arr (fun a y => Kf a (sp y)) B) (hK : ∀ i a, Kf a i = KC T (i, a)) (hT : Maj T)
    (hB : ∀ k < 7, ∀ k' < 7, ∀ i < DD (nn k), ∀ j < DD (nn k'), ⟪B k i, B k' j⟫_ℂ = if k = k' ∧ i = j then 1 else 0) (hF : Full T (exV B (fun _ => 1) seedV))
    (X : Fin 3 → ℤ) (x : TrialCoordinates) (hx : ∀ i a, x i a = if i = sp a then (X a : ℝ) else 0) (f : Family) (p : ℕ) :
    familyOperator (fun a i => (Kf a i).restrictScalars ℝ) f p x (exV B (fun _ => 1) seedV) = exV B (fun _ => ((Real.sqrt 2 ^ p * κF f : ℝ) : ℂ)) fun k => zp X p k (cA f X k) := by
  have fin (g : V →L[ℝ] V) (hg : g (exV B (fun _ => 1) seedV) = exV B (fun _ => ((κF f : ℝ) : ℂ)) (cA f X)) :
      (coreY (fun a i => (Kf a i).restrictScalars ℝ) x ^ p * g) (exV B (fun _ => 1) seedV) = exV B (fun _ => ((Real.sqrt 2 ^ p * κF f : ℝ) : ℂ)) fun k => zp X p k (cA f X k) := by
    rw [mul_apply_eq_comp, hg, y_pow h X x hx]
  cases f with
  | S => rw [fam_S]; exact fin 1 ((one_clm _).trans (exV_congr B (fun _ _ => Complex.ofReal_one.symm) fun _ _ => rfl))
  | Phi =>
    rw [fam_Phi]; refine fin _ ?_
    rw [phi_eval Kf X x hx, phi_array h X seedV, ← Complex.coe_smul, exV_scale]
    exact exV_congr B (fun _ _ => by change _ = ((8 / Real.sqrt 2 : ℝ) : ℂ); push_cast; ring) fun _ _ => rfl
  | H3 => rw [fam_H3]; exact fin _ (h3_core h (fun a y u => by rw [hK, FCP.LowRecords.KC_Kv]) hT hB hF X x hx _ (fun a i u => by rw [← FCP.LowRecords.KC_Kv, ← hK]; rfl))

theorem full_scale {w : V} {r : ℝ} (hr : r ≠ 0) (h : Full T (r • w)) : Full T w := fun π => by
  obtain ⟨U, ε, hU⟩ := h π
  refine ⟨U, ε, ⟨hU.inner, hU.add, hU.smul, ?_, hU.sq, hU.act⟩⟩
  have := hU.fix
  rw [← Complex.coe_smul, hU.smul] at this
  exact smul_right_injective V (Complex.ofReal_ne_zero.mpr hr) this

theorem rp_exV (hB : ∀ k < 7, ∀ k' < 7, ∀ i < DD (nn k), ∀ j < DD (nn k'), ⟪B k i, B k' j⟫_ℂ = if k = k' ∧ i = j then 1 else 0) (r a b : ℝ) (v w : ℕ → ℕ → ℤ) :
    FCP.ReducedTrial.rp (r • exV B (fun _ => (a : ℂ)) v) (r • exV B (fun _ => (b : ℂ)) w) = r ^ 2 * (a * b) * (∑ k ∈ range 7, dsum k (v k) (w k) : ℤ) := by
  rw [FCP.ReducedTrial.rp_smul_left, FCP.ReducedTrial.rp_smul_right]
  unfold FCP.ReducedTrial.rp
  rw [exV_inner B hB]
  simp only [Complex.conj_ofReal]
  rw [← mul_sum, ← Complex.ofReal_mul]
  have : (∑ k ∈ range 7, ((∑ j ∈ range (DD (nn k)), v k j * w k j : ℤ) : ℂ)) = (((∑ k ∈ range 7, dsum k (v k) (w k) : ℤ) : ℝ) : ℂ) := by unfold dsum; push_cast; rfl
  rw [this, ← Complex.ofReal_mul]
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]; ring

theorem fam_scale (K : TrialColor → SpaceIndex → V →L[ℝ] V) (f : Family) (p : ℕ) (x : TrialCoordinates) (r : ℝ) (w : V) : familyOperator K f p x (r • w) = r • familyOperator K f p x w := map_smul _ _ _
end Gen

/-! ### The literal cores -/
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
theorem lit_KC (i : Fin 9) (a : Fin 3) : originalTrialK pairedAlgebraData a i = KC th (i, a) :=
  ContinuousLinearMap.ext fun w => (K_literal a i w).trans (FCP.LowRecords.KC_Kv th (i, a) w).symm
theorem seed_exV : s₀ = (1 / Real.sqrt 8072064 : ℝ) • exV bs (fun _ => 1) seedV := by
  have h := FCP.PointPowers.seed_family
  rw [seed_EV] at h; exact h
theorem bs_orth : ∀ k < 7, ∀ k' < 7, ∀ i < DD (nn k), ∀ j < DD (nn k'), ⟪bs k i, bs k' j⟫_ℂ = if k = k' ∧ i = j then 1 else 0 := fun _ hk _ hk' _ hi _ hj => bs_inner hk hk' hi hj
theorem seed_full' : Full th (exV bs (fun _ => 1) seedV) := by
  have h := seed_full
  rw [seed_exV] at h
  exact full_scale (by positivity) h

theorem core_point (X : Fin 3 → ℤ) (f : Family) (p : ℕ) :
    originalTrialCore pairedAlgebraData s₀ f p (pt X) = (1 / Real.sqrt 8072064 : ℝ) • exV bs (fun _ => ((Real.sqrt 2 ^ p * κF f : ℝ) : ℂ)) fun k => zp X p k (cA f X k) := by
  have g := core_gen (Kf := originalTrialK pairedAlgebraData) KK_arr lit_KC maj₀ bs_orth seed_full' X (trialCoordinates (pt X)) (lit_eq X) f p
  rw [← g, ← fam_scale, ← seed_exV]; rfl

/-- **Values at integer points.** -/
theorem cform_point (X : Fin 3 → ℤ) (f g : Family) (p q : ℕ) :
    cform f p g q (pt X) = (Real.sqrt 2 ^ (p + q) * (κF f * κF g)) * (Gs f g X p q : ℝ) / 8072064 := by
  unfold cform
  rw [core_point, core_point, rp_exV bs_orth, div_pow, one_pow, Real.sq_sqrt (by norm_num), pow_add]
  unfold Gs; ring

#print axioms core_point
#print axioms cform_point
end
end FCP.BlockArrays
