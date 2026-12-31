import SeedTotal
import SeedMoments

/-! LOCAL CANDIDATE, not qualified. The literal `Φ` source at a diagonal point, on arrays.

* `phi_eval`: at `x_{i a} = X_a` for `i = sp a` (else zero), `√2 Φ(x) w = 160 s Z w − Z³ w − Σ_{d<c} A_{dc}² Z w`, with
  `Z = Σ_a X_a K_{a, sp a}` and `A_{dc} = X_d K_{c, sp d} − X_c K_{d, sp c}`. The order is the literal one: the colour
  square acts on the left of `Z`.
* `list_act`: an integer combination of contractions with the same unit is one array operator.
* `phi_array`: `√2 Φ(x) (EV 1 v) = EV 8 (phiV X v)` with an integer array `phiV X v`. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.BlockArrays
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.DigitArrays
open FCP.TriangleGauge (sp)
open FCP.SeedMoments (lit pt)
open Finset

/-! ### Combinations of the matrices -/
/-- `Σ c · M` for `(c, a, x)` in the list, matrices by colour and label. -/
def cmM (k : ℕ) (L : List (ℤ × Fin 3 × Fin 3)) : Mat :=
  (List.range (nn k)).map fun r => (L.map fun e => match e.1 with | .ofNat 0 => [] | c => scR c ((R e.2.1.val e.2.2.val k).getD r [])).flatten
/-- The array operator of a combination. -/
def opT (L : List (ℤ × Fin 3 × Fin 3)) (k : ℕ) (v : ℕ → ℤ) : ℕ → ℤ := sumV (nn k) (lvs (nn k) (cmM k L)) v

theorem rowV_flat (x : ℕ → ℤ) : ∀ L : List (List (ℕ × ℤ)), rowV L.flatten x = (L.map fun r => rowV r x).sum
  | [] => rfl
  | r :: L => by rw [List.flatten_cons, rowV_append, rowV_flat x L, List.map_cons, List.sum_cons]
theorem cm_row (k r : ℕ) (hr : r < nn k) (L : List (ℤ × Fin 3 × Fin 3)) (x : ℕ → ℤ) :
    rowV ((cmM k L).getD r []) x = (L.map fun e => e.1 * rowV ((R e.2.1.val e.2.2.val k).getD r []) x).sum := by
  unfold cmM
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hr), List.getElem_map, List.getElem_range, rowV_flat, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  change rowV (match e.1 with | .ofNat 0 => [] | c => _) x = _
  split
  · next h => rw [h]; change 0 = (0 : ℤ) * _; rw [zero_mul]
  · exact rowV_sc _ _ _
theorem opT_eq {k : ℕ} (hk : k < 7) (L : List (ℤ × Fin 3 × Fin 3)) (v : ℕ → ℤ) (j : ℕ) :
    opT L k v j = (L.map fun e => e.1 * sumV (nn k) (lvs (nn k) (R e.2.1.val e.2.2.val k)) v j).sum := by
  have h (s : ℕ) : lv (cmM k L) (nn k) s v j = (L.map fun e => e.1 * lv (R e.2.1.val e.2.2.val k) (nn k) s v j).sum := by
    unfold lv; exact cm_row k _ (Nat.mod_lt _ (nn_pos hk)) L _
  unfold opT sumV lvs
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, h, mul_add]
  rw [← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]

/-! ### Generic space -/
section Gen
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]

theorem exV_add (B : ℕ → ℕ → A) (c : ℕ → ℂ) (v w : ℕ → ℕ → ℤ) : exV B c v + exV B c w = exV B c fun k j => v k j + w k j := by
  unfold exV; rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [← smul_add, ← ex_add]
theorem exV_scale (B : ℕ → ℕ → A) (z : ℂ) (c : ℕ → ℂ) (v : ℕ → ℕ → ℤ) : z • exV B c v = exV B (fun k => z * c k) v := by
  unfold exV; rw [smul_sum]; exact sum_congr rfl fun k _ => by rw [smul_smul]
/-- Integers move from the coefficients to the array. -/
theorem exV_int (B : ℕ → ℕ → A) (c : ℕ → ℂ) (s : ℕ → ℤ) (v : ℕ → ℕ → ℤ) : exV B (fun k => c k * s k) v = exV B c fun k j => s k * v k j := by
  unfold exV; exact sum_congr rfl fun k _ => by rw [mul_smul]; exact congrArg _ (ex_smul (B k) _ (s k) (v k)).symm
theorem exV_congr (B : ℕ → ℕ → A) {c c' : ℕ → ℂ} {v v' : ℕ → ℕ → ℤ} (hc : ∀ k < 7, c k = c' k) (hv : ∀ k < 7, v k = v' k) : exV B c v = exV B c' v' := by
  unfold exV; exact sum_congr rfl fun k hk => by rw [hc k (mem_range.mp hk), hv k (mem_range.mp hk)]
theorem exV_nil (B : ℕ → ℕ → A) (c : ℕ → ℂ) : exV B c (fun _ _ => 0) = 0 := by
  unfold exV ex; exact sum_eq_zero fun k _ => by simp

/-- `Σ c K_{a,x}`. -/
def lcK (K : Fin 3 → Fin 3 → A →L[ℂ] A) (L : List (ℤ × Fin 3 × Fin 3)) (w : A) : A := (L.map fun e => (e.1 : ℝ) • K e.2.1 e.2.2 w).sum
/-- The hypothesis on the nine operators. -/
def Arr (K : Fin 3 → Fin 3 → A →L[ℂ] A) (B : ℕ → ℕ → A) : Prop := ∀ a x c v, K a x (exV B c v) =
  exV B (fun k => 2 * uc (un a.val x.val k) * c k) (fun k => sumV (nn k) (lvs (nn k) (R a.val x.val k)) (v k))

theorem list_act {K : Fin 3 → Fin 3 → A →L[ℂ] A} {B : ℕ → ℕ → A} (h : Arr K B) (u : ℕ → Bool) (c : ℕ → ℂ) (v : ℕ → ℕ → ℤ) :
    ∀ L : List (ℤ × Fin 3 × Fin 3), (∀ e ∈ L, ∀ k < 7, un e.2.1.val e.2.2.val k = u k) → lcK K L (exV B c v) = exV B (fun k => 2 * uc (u k) * c k) (fun k => opT L k (v k))
  | [], _ => by
    unfold lcK; rw [List.map_nil, List.sum_nil, ← exV_nil B fun k => 2 * uc (u k) * c k]
    exact exV_congr B (fun _ _ => rfl) fun k hk => funext fun j => (opT_eq hk [] (v k) j).symm
  | e :: L, hu => by
    have ih := list_act h u c v L fun e' he => hu e' (List.mem_cons_of_mem _ he)
    unfold lcK at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, h]
    have r : ∀ (n : ℤ) (w : A), (n : ℝ) • w = (n : ℂ) • w := fun n w => by rw [← Complex.coe_smul]; push_cast; rfl
    rw [r, exV_scale, exV_congr B (c' := fun k => 2 * uc (u k) * c k * ((fun _ => e.1) k : ℤ)) (v' := fun k => sumV (nn k) (lvs (nn k) (R e.2.1.val e.2.2.val k)) (v k))
      (fun k hk => by rw [hu e List.mem_cons_self k hk]; ring) (fun _ _ => rfl), exV_int, exV_add]
    exact exV_congr B (fun _ _ => rfl) fun k hk => funext fun j => by rw [opT_eq hk, opT_eq hk, List.map_cons, List.sum_cons]

/-! ### The arrays of `Φ` -/
def zL (X : Fin 3 → ℤ) : List (ℤ × Fin 3 × Fin 3) := [(X 0, 0, 0), (X 1, 1, 1), (X 2, 2, 2)]
def aL (X : Fin 3 → ℤ) (d c : Fin 3) : List (ℤ × Fin 3 × Fin 3) := [(X d, c, d), (-X c, d, c)]
/-- Square of the unit. -/
def sq (u : Bool) : ℤ := bif u then -1 else 1
theorem uc_sq (u : Bool) : uc u * uc u = sq u := by cases u <;> unfold uc sq <;> simp
def phiV (X : Fin 3 → ℤ) (v : ℕ → ℕ → ℤ) (k j : ℕ) : ℤ :=
  let z := opT (zL X) k (v k)
  40 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * z j + -1 * opT (zL X) k (opT (zL X) k z) j + -sq (un 1 0 k) * opT (aL X 0 1) k (opT (aL X 0 1) k z) j +
    -sq (un 2 0 k) * opT (aL X 0 2) k (opT (aL X 0 2) k z) j + -sq (un 2 1 k) * opT (aL X 1 2) k (opT (aL X 1 2) k z) j

theorem un_sym : ∀ (a x : Fin 3), ∀ k < 7, un a.val x.val k = un x.val a.val k := by decide
theorem un_diag : ∀ (a : Fin 3), ∀ k < 7, un a.val a.val k = false := by decide

/-- `Φ` without `1/√2`. -/
def phG (K : Fin 3 → Fin 3 → A →L[ℂ] A) (X : Fin 3 → ℤ) (w : A) : A :=
  (160 * ((X 0 : ℝ) ^ 2 + (X 1 : ℝ) ^ 2 + (X 2 : ℝ) ^ 2)) • lcK K (zL X) w - lcK K (zL X) (lcK K (zL X) (lcK K (zL X) w)) -
    (lcK K (aL X 0 1) (lcK K (aL X 0 1) (lcK K (zL X) w)) + lcK K (aL X 0 2) (lcK K (aL X 0 2) (lcK K (zL X) w)) + lcK K (aL X 1 2) (lcK K (aL X 1 2) (lcK K (zL X) w)))

theorem z_act {K : Fin 3 → Fin 3 → A →L[ℂ] A} {B : ℕ → ℕ → A} (h : Arr K B) (X : Fin 3 → ℤ) (c : ℕ → ℂ) (v : ℕ → ℕ → ℤ) :
    lcK K (zL X) (exV B c v) = exV B (fun k => 2 * c k) (fun k => opT (zL X) k (v k)) := by
  rw [list_act h (fun _ => false) c v (zL X) (by
    intro e he k hk
    unfold zL at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact un_diag 0 k hk
    · exact un_diag 1 k hk
    · exact un_diag 2 k hk)]
  exact exV_congr B (fun k _ => by change 2 * 1 * c k = _; ring) fun _ _ => rfl
theorem a_act {K : Fin 3 → Fin 3 → A →L[ℂ] A} {B : ℕ → ℕ → A} (h : Arr K B) (X : Fin 3 → ℤ) (d e : Fin 3) (c : ℕ → ℂ) (v : ℕ → ℕ → ℤ) :
    lcK K (aL X d e) (lcK K (aL X d e) (exV B c v)) = exV B (fun k => 4 * c k * (sq (un e.val d.val k) : ℤ)) (fun k => opT (aL X d e) k (opT (aL X d e) k (v k))) := by
  have hu : ∀ p ∈ aL X d e, ∀ k < 7, un p.2.1.val p.2.2.val k = un e.val d.val k := by
    intro p hp k hk
    unfold aL at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rfl
    · exact un_sym d e k hk
  rw [list_act h (fun k => un e.val d.val k) c v _ hu, list_act h (fun k => un e.val d.val k) _ _ _ hu]
  exact exV_congr B (fun k _ => by rw [← uc_sq]; ring) fun _ _ => rfl

/-- **The array of `Φ`.** -/
theorem phi_array {K : Fin 3 → Fin 3 → A →L[ℂ] A} {B : ℕ → ℕ → A} (h : Arr K B) (X : Fin 3 → ℤ) (v : ℕ → ℕ → ℤ) :
    phG K X (exV B (fun _ => 1) v) = exV B (fun _ => 8) (phiV X v) := by
  have e : ∀ (s : ℕ → ℤ) (c : ℕ → ℂ) (w : ℕ → ℕ → ℤ), (∀ k, c k = 8 * s k) → exV B c w = exV B (fun _ => 8) fun k j => s k * w k j := fun s c w hc => by
    rw [← exV_int]; exact exV_congr B (fun k _ => hc k) fun _ _ => rfl
  have n : ∀ (c : ℕ → ℂ) (w : ℕ → ℕ → ℤ), -exV B c w = exV B (fun k => -c k) w := fun c w => by
    rw [← neg_one_smul ℂ, exV_scale]; exact exV_congr B (fun k _ => by ring) fun _ _ => rfl
  have r : ∀ (t : ℝ) (w : A), t • w = (t : ℂ) • w := fun t w => (Complex.coe_smul t w).symm
  unfold phG
  rw [z_act h, a_act h X 0 1, a_act h X 0 2, a_act h X 1 2, z_act h, z_act h, r, exV_scale, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, n, n, n, n]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (e (fun _ => 40 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2)) _ _ fun k => ?_) (e (fun _ => -1) _ _ fun k => ?_))
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (e (fun k => -sq (un 1 0 k)) _ _ fun k => ?_) (e (fun k => -sq (un 2 0 k)) _ _ fun k => ?_)) (e (fun k => -sq (un 2 1 k)) _ _ fun k => ?_))).trans ?_
  · push_cast; ring
  · push_cast; ring
  · push_cast; change -(4 * (2 * 1) * ((sq (un 1 0 k) : ℤ) : ℂ)) = _; ring
  · push_cast; change -(4 * (2 * 1) * ((sq (un 2 0 k) : ℤ) : ℂ)) = _; ring
  · push_cast; change -(4 * (2 * 1) * ((sq (un 2 1 k) : ℤ) : ℂ)) = _; ring
  simp only [exV_add]
  refine exV_congr B (fun _ _ => rfl) fun k _ => funext fun j => ?_
  unfold phiV; ring

/-! ### The literal formula -/
open private colorSquare phiNumerator from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores in
/-- **`Φ` at a diagonal point**, in the literal order. -/
theorem phi_eval (Kf : Fin 3 → Fin 9 → A →L[ℂ] A) (X : Fin 3 → ℤ) (x : TrialCoordinates) (hx : ∀ i a, x i a = if i = sp a then (X a : ℝ) else 0) (w : A) :
    phiOperator (fun a i => (Kf a i).restrictScalars ℝ) x w = (1 / Real.sqrt 2 : ℝ) • phG (fun a y => Kf a (sp y)) X w := by
  have hz (w : A) : coreZ (fun a i => (Kf a i).restrictScalars ℝ) x w = lcK (fun a y => Kf a (sp y)) (zL X) w := by
    unfold coreZ lcK zL
    simp only [_root_.sum_apply, _root_.smul_apply, hx, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, Fin.sum_univ_three, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, add_assoc]
    rfl
  have hc (d c : Fin 3) (w : A) : (colorEntry (fun a i => (Kf a i).restrictScalars ℝ) x d c - colorEntry (fun a i => (Kf a i).restrictScalars ℝ) x c d) w = lcK (fun a y => Kf a (sp y)) (aL X d c) w := by
    have t (d c : Fin 3) : colorEntry (fun a i => (Kf a i).restrictScalars ℝ) x d c w = (X d : ℝ) • Kf c (sp d) w := by
      unfold colorEntry
      simp only [_root_.sum_apply, _root_.smul_apply, hx, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]; rfl
    rw [_root_.sub_apply, t, t]
    unfold lcK aL
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
    push_cast; rw [neg_smul, sub_eq_add_neg]
  have hs : invariantS x = (X 0 : ℝ) ^ 2 + (X 1 : ℝ) ^ 2 + (X 2 : ℝ) ^ 2 := by
    unfold invariantS
    rw [sum_comm]
    simp only [hx, ite_pow, zero_pow two_ne_zero, sum_ite_eq', mem_univ, ite_true, Fin.sum_univ_three]
  have hb (w : A) : colorSquare (fun a i => (Kf a i).restrictScalars ℝ) x w = lcK (fun a y => Kf a (sp y)) (aL X 0 1) (lcK (fun a y => Kf a (sp y)) (aL X 0 1) w) +
      lcK (fun a y => Kf a (sp y)) (aL X 0 2) (lcK (fun a y => Kf a (sp y)) (aL X 0 2) w) + lcK (fun a y => Kf a (sp y)) (aL X 1 2) (lcK (fun a y => Kf a (sp y)) (aL X 1 2) w) := by
    unfold colorSquare
    rw [Fin.sum_univ_three, show Ioi (0 : Fin 3) = {1, 2} by decide, show Ioi (1 : Fin 3) = {2} by decide, show Ioi (2 : Fin 3) = ∅ by decide, sum_pair (by decide), sum_singleton, sum_empty, add_zero]
    simp only [_root_.add_apply, pow_two, mul_apply_eq_comp, hc]
  unfold phiOperator phiNumerator phG
  rw [_root_.smul_apply, mul_apply_eq_comp, _root_.sub_apply, _root_.sub_apply, _root_.smul_apply, hz, hb, hs, pow_two (coreZ _ x), mul_apply_eq_comp, hz, hz]
  rfl
end Gen

theorem lit_eq (X : Fin 3 → ℤ) (i : Fin 9) (a : Fin 3) : trialCoordinates (pt X) i a = if i = sp a then (X a : ℝ) else 0 := rfl
theorem KK_arr : Arr KK bs := K_array

#print axioms phi_array
#print axioms phi_eval
end
end FCP.BlockArrays
