import LeftB

/-! LOCAL CANDIDATE, not qualified. The literal `H₃` source on stored arrays.

* `left_sum`: `Σ_{i=1}^{9} r_i w = 3328 u_{cd}`, nine labels on the left, one array of integers up to 60 on the right;
* `h3_array`: at a diagonal point with integer entries `X`, `H₃(x) w = -(416 / (55 √2)) Σ_c Σ_{d ≠ c} t_{dc}(X) u_{cd}`,
  `t_{dc} = X_c (10 X_d² − 2 s − 4 X_c²)`. The normalization `1/(2√2·330)` is the literal one. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.BlockArrays
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.DigitArrays FCP.ColourSpin FCP.H3Source FCP.RowSwap FCP.LiteralGenerators FCP.FieldPackage
open FCP.TriangleGauge (sp)
open Finset
open scoped InnerProductSpace

section Gen
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
theorem exV_congr' (B : ℕ → ℕ → V) {c : ℕ → ℂ} {v v' : ℕ → ℕ → ℤ} (hv : ∀ k < 7, ∀ j < DD (nn k), v k j = v' k j) : exV B c v = exV B c v' := by
  unfold exV; exact sum_congr rfl fun k hk => by rw [ex_congr (hv k (mem_range.mp hk))]
/-- A real or complex multiple of an array. -/
theorem gv_scale {B : ℕ → ℕ → V} {f : ℕ → ℕ → ℕ → ℤ} (t : ℂ) (m n : ℤ) (e : Ex) : (t * m) • gv B f (fun _ => (n, 0)) e = t • gv B f (fun _ => (m * n, 0)) e := by
  unfold gv; rw [exV_scale, exV_scale]
  exact exV_congr B (fun _ _ => by unfold cz; push_cast; ring) fun _ _ => rfl
end Gen

section Vec
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {T : Idx → V →L[ℂ] V} {K : Fin 3 → Fin 3 → V →L[ℂ] V} {B : ℕ → ℕ → V}
variable (h : Arr K B) (hK : ∀ a x u, Kv T (sp x, a) u = K a x u)
  (hB : ∀ k < 7, ∀ k' < 7, ∀ i < DD (nn k), ∀ j < DD (nn k'), ⟪B k i, B k' j⟫_ℂ = if k = k' ∧ i = j then 1 else 0)
include h hK

/-- The polynomial of `W_k`. -/
theorem qk_vec (κ p q r : ℂ) (hp : p = κ * (-471360 : ℤ)) (hq : 4 * q = κ * (15824 : ℤ)) (hr : 16 * r = κ * (-121 : ℤ)) (c : Fin 3) :
    qk T p q r (sp c) (gv B f₀ z1 (.b 0)) = κ • gv B f₀ z1 (gE c (.b 0)) := by
  have w1 := wk_vec h hK f₀ (.b 0) c z1 fun _ => rfl
  have w2 := wk_vec h hK f₀ (wE c (.b 0)) c (fun k => (4 * (z1 k).1, 0)) fun _ => rfl
  unfold qk
  rw [w1, w2]
  have s := (gv_add (B := B) (f := f₀) (z := z1) (z₁ := z1) (z₂ := fun _ => (-121 * 1, 0)) (fun _ => 1) (fun _ => -121) (.s (fun _ => -471360) (.b 0) (fun _ => 15824) (wE c (.b 0))) (wE c (wE c (.b 0))) (by decide)).symm
  have s' := (gv_add (B := B) (f := f₀) (z := z1) (z₁ := fun _ => (-471360 * 1, 0)) (z₂ := fun _ => (15824 * 1, 0)) (fun _ => -471360) (fun _ => 15824) (.b 0) (wE c (.b 0)) (by decide)).symm
  change _ = κ • gv B f₀ z1 (.s _ (.s _ _ _ _) _ _)
  rw [s, s', smul_add, smul_add, ← gv_scale, ← gv_scale, ← gv_scale, ← hp, ← hq, ← hr]
  have t1 : gv B f₀ (fun k => (4 * (z1 k).1, 0)) (wE c (.b 0)) = (4 : ℂ) • gv B f₀ (fun _ => (1, 0)) (wE c (.b 0)) := by
    have := gv_scale (B := B) (f := f₀) 1 4 1 (wE c (.b 0))
    rw [one_smul, one_mul] at this; push_cast at this; exact this.symm
  have t2 : gv B f₀ (fun k => (4 * (4 * (z1 k).1), 0)) (wE c (wE c (.b 0))) = (16 : ℂ) • gv B f₀ (fun _ => (1, 0)) (wE c (wE c (.b 0))) := by
    have := gv_scale (B := B) (f := f₀) 1 16 1 (wE c (wE c (.b 0)))
    rw [one_smul, one_mul] at this; push_cast at this; exact this.symm
  rw [t1, t2, smul_smul, smul_smul, mul_comm q, mul_comm r]; rfl

/-- The stored array as a vector. -/
theorem rr_u {c d : Fin 3} (hcd : c ≠ d) (κ : ℂ) (hκ : κ * (4515840 : ℤ) = 416) :
    rr T c d (sp c) (sp c) (κ • gv B f₀ z1 (gE c (.b 0))) = (416 : ℂ) • gv B (f₂ c d) (fun _ => (8, 0)) (.b 1) := by
  rw [rr_smul T c d (sp c) (sp c) κ _ (gv B f₀ z1 (gE c (.b 0))) fun a => Kv_smul T κ _ _, rr_vec h hK f₀ (gE c (.b 0)) c d c]
  have e : gv B f₀ (fun _ => (8, 0)) (rrE c d c (gE c (.b 0))) = ((4515840 : ℤ) : ℂ) • gv B (f₂ c d) (fun _ => (8, 0)) (.b 1) := by
    unfold gv
    rw [exV_scale, exV_congr B (v' := sem (f₂ c d) (.b 1)) (fun _ _ => mul_comm _ (cz (8, 0))) (fun _ _ => rfl), exV_int B (fun _ => cz (8, 0)) (fun _ => 4515840)]
    exact exV_congr' B fun k hk j hj => u_val hcd hk hj
  rw [e, smul_smul, hκ]

include hB
theorem left_sum (hF : Full T (gv B f₀ z1 (.b 0))) {c d : Fin 3} (hcd : c ≠ d) :
    ∑ i, rr T c d (sp c) i (gv B f₀ z1 (.b 0)) = (416 : ℂ) • gv B (f₂ c d) (fun _ => (8, 0)) (.b 1) := by
  have ho : ∀ c : Fin 3, sp (oth c).1 ≠ sp c ∧ sp (oth c).2 ≠ sp c ∧ sp (oth c).1 ≠ sp (oth c).2 := by decide
  have κe : ((13 / 141120 : ℂ)) * (4515840 : ℤ) = 416 := by push_cast; norm_num
  have q := qk_vec h hK (13 / 141120) (13 / 141120 * (-471360 : ℤ)) (13 / 141120 * (15824 : ℤ) / 4) (13 / 141120 * (-121 : ℤ) / 16) rfl (by ring) (by ring) c
  have u := rr_u h hK hcd (13 / 141120) κe
  have r (y : Fin 3) : rr T c d (sp c) (sp y) (gv B f₀ z1 (.b 0)) = gv B (f₂ c d) (fun _ => (8, 0)) (rrE c d y (.b 0)) := rr_vec h hK (f₂ c d) (.b 0) c d y
  have g : gv B (f₂ c d) (fun _ => (8, 0)) (rE c d) = rr T c d (sp c) (sp c) (gv B f₀ z1 (.b 0)) - rr T c d (sp c) (sp c) (qk T (13 / 141120 * (-471360 : ℤ)) (13 / 141120 * (15824 : ℤ) / 4) (13 / 141120 * (-121 : ℤ) / 16) (sp c) (gv B f₀ z1 (.b 0))) := by
    rw [q, u, r c]
    have s := gv_scale (B := B) (f := f₂ c d) 1 416 8 (.b 1)
    rw [one_smul, one_mul] at s; push_cast at s
    rw [s]
    exact (gv_sub (z := fun _ => (8, 0)) (fun _ => 1) (fun _ => -416) _ _ (by decide)).symm
  have b := fun k (hk : k < 7) => b_all hcd hk
  have b' := fun k (hk : k < 7) => h_all hcd hk
  unfold bOk at b; unfold hOk at b'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b b'
  have ev {e e' : Ex} {val : ℕ → ℤ} (hv : ∀ k < 7, dsum k (sem (f₂ c d) e k) (sem (f₂ c d) e' k) = val k) :
      ⟪gv B (f₂ c d) (fun _ => (8, 0)) e, gv B (f₂ c d) (fun _ => (8, 0)) e'⟫_ℂ = ((64 * ∑ k ∈ range 7, 1 * val k : ℤ) : ℂ) :=
    gv_val hB _ _ _ (fun _ => 1) 64 (fun _ _ => by decide) e e' val hv
  have e1 := ev fun k hk => (dt_eq hk (by decide) (st₂ hcd hk) (b k hk).1.1 (b k hk).1.1).trans (b k hk).2.1
  have e2 := ev fun k hk => (dt_eq hk (by decide) (st₂ hcd hk) (b k hk).1.2 (b k hk).1.1).trans (b k hk).2.2
  have e3 := ev fun k hk => (dt_eq hk (by decide) (st₂ hcd hk) (b' k hk).1.1 (b' k hk).1.1).trans (b' k hk).2.1
  have e4 := ev fun k hk => (dt_eq hk (by decide) (st₂ hcd hk) (b' k hk).1.1 (b' k hk).1.2).trans (b' k hk).2.2
  have e2' : ⟪gv B (f₂ c d) (fun _ => (8, 0)) (rE c d), gv B (f₂ c d) (fun _ => (8, 0)) (rrE c d (oth c).1 (.b 0))⟫_ℂ = ((64 * ∑ k ∈ range 7, 1 * tP k : ℤ) : ℂ) := by
    rw [← inner_conj_symm, e2, map_intCast]
  have z : (64 * ∑ k ∈ range 7, 1 * tG k) + 8 * ((64 * ∑ k ∈ range 7, 1 * tP k) + (64 * ∑ k ∈ range 7, 1 * tP k)) + 8 * (64 * ∑ k ∈ range 7, 1 * tQ k) + 56 * (64 * ∑ k ∈ range 7, 1 * tR k) = 0 := by decide
  rw [rr_sum hF c d (ho c).1 (ho c).2.1 (ho c).2.2 _ _ _ _ g (by
    rw [r, r, e1, e2, e2', e3, e4]; exact_mod_cast z), q, u]

/-! ### The literal operator -/
/-- Integer coefficient of the trace. -/
def tz (X : Fin 3 → ℤ) (d c : Fin 3) : ℤ := if d = c then 0 else X c * (10 * X d ^ 2 - 2 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) - 4 * X c ^ 2)
/-- The integer array of `H₃`. -/
def h3V (X : Fin 3 → ℤ) (k j : ℕ) : ℤ :=
  tz X 1 0 * uV 0 1 k j + tz X 2 0 * uV 0 2 k j + tz X 0 1 * uV 1 0 k j + tz X 2 1 * uV 1 2 k j + tz X 0 2 * uV 2 0 k j + tz X 1 2 * uV 2 1 k j

/-- **`H₃` at a diagonal point.** -/
theorem h3_array (hT : Maj T) (hF : Full T (gv B f₀ z1 (.b 0))) (X : Fin 3 → ℤ) (x : TrialCoordinates) (hx : ∀ i a, x i a = if i = sp a then (X a : ℝ) else 0)
    (Kr : TrialColor → SpaceIndex → V →L[ℝ] V) (hr : ∀ a i u, Kr a i u = Kv T (i, a) u) :
    h3Operator Kr x (gv B f₀ z1 (.b 0)) = exV B (fun _ => ((-(416 / (55 * Real.sqrt 2)) : ℝ) : ℂ)) (h3V X) := by
  have c := contraction_apply hT (fun a => (X a : ℝ)) x hx _ (dd_all h hK hB hF) (ee_all h hK hB hF) Kr hr
  unfold h3Operator
  rw [_root_.smul_apply]
  refine (congrArg (fun y => (1 / (2 * Real.sqrt 2 * 330) : ℝ) • y) c).trans ?_
  have t (d c : Fin 3) : (if d = c then 0 else tc (fun a => (X a : ℝ)) d c) • ∑ i, rr T c d (sp c) i (gv B f₀ z1 (.b 0)) = exV B (fun _ => 3328) fun k j => tz X d c * uV c.val d.val k j := by
    by_cases hd : d = c
    · rw [ite_eq_left hd, zero_smul, ← exV_nil B fun _ => 3328]
      exact exV_congr' B fun k _ j _ => by unfold tz; rw [ite_eq_left hd, zero_mul]
    · rw [ite_eq_right hd, left_sum h hK hB hF (Ne.symm hd), ← exV_int B (fun _ => 3328) fun _ => tz X d c, ← Complex.coe_smul]
      unfold gv; rw [exV_scale, exV_scale]
      refine exV_congr B (fun k _ => ?_) fun _ _ => rfl
      unfold cz tz tc; rw [ite_eq_right hd]; push_cast; ring
  simp only [t, Fin.sum_univ_three, exV_add]
  rw [← Complex.coe_smul, ← Complex.coe_smul, exV_scale, exV_scale]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  refine (exV_congr B (fun k _ => ?_) fun k _ => funext fun j => ?_)
  · norm_cast; field_simp; norm_num
  · unfold h3V
    have z : ∀ c, tz X c c = 0 := fun c => ite_eq_left rfl
    rw [z, z, z]; change _ = tz X 1 0 * uV 0 1 k j + tz X 2 0 * uV 0 2 k j + tz X 0 1 * uV 1 0 k j + tz X 2 1 * uV 1 2 k j + tz X 0 2 * uV 2 0 k j + tz X 1 2 * uV 2 1 k j
    simp only [zero_mul]; ring!
end Vec

#print axioms left_sum
#print axioms h3_array
end
end FCP.BlockArrays
