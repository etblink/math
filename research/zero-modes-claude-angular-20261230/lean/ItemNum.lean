import TauBeta
import PhiDer
import CoreTools

/-! LOCAL CANDIDATE, not qualified. The items of `PointForm` on stored arrays.

`FA u f w A` (`RA`): the literals `A` store (reversed) the integer coordinates of `w` in the block basis, with factor `f` and units `u`, bound `2^49`;
`F2`, `R2`: the same for the images under bilinears with the spare row, twelve arrays (two halves, six levels). **`fa_rp`**, **`f2_rp`**: inner products are
integer sums of the literals. `FT`, `RT`, `FB`: the vectors of an item; **`tI_num`**, **`bI_num`**: its two values. `on_F`, `dg_F`, `mx_F`, `tw_F`, `F_R`,
`F2_R`: one Boolean check for each stored array. -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace FCP.ItemNum
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.DigitArrays FCP.BlockArrays FCP.WardDiag FCP.ReducedTrial FCP.GenAct FCP.TauBeta FCP.TwoCol FCP.OneCol FCP.BlockForm FCP.MatField FCP.PureRecords
open FCP.LiteralGenerators (th maj₀)
open FCP.TwoTab (np kp)
open FCP.OneTab (qu qd)
open FCP.TriangleGauge (sp)
open FCP.LineRule (Lp)
open FCP.SeedMoments (lit)
open scoped InnerProductSpace

/-! ### Inner products -/
def dw (k X Y : ℕ) : ℤ := dotL W (DD (nn k)) 17 (2 ^ 49) (re W (DD (nn k)) (2 ^ B) (2 ^ 49) X) (re W (DD (nn k)) (2 ^ B) (2 ^ 49) Y)
theorem dw_rep {k X Y : ℕ} {u v : ℕ → ℤ} (hk : k < 7) (hX : St k 49 u X) (hY : Rev k (2 ^ 49) v Y) : ∑ j ∈ range (DD (nn k)), u j * v j = dw k X Y := by
  obtain ⟨v', hv, r⟩ := hY
  have rm : ∀ k < 7, DD (nn k) * (2 ^ 17 * 2 ^ 17) < 2 ^ W ∧ DD (nn k) * 2 ^ 17 + 1 < 2 ^ W := by decide
  exact dotL_rep ⟨by decide, by decide⟩ (DD_pos k hk) (re_rep (by decide) hX le_rfl (by decide)) (re_rep (by decide) hv le_rfl (by decide)) le_rfl le_rfl r (by decide) (rm k hk).1 (by decide) (rm k hk).2
theorem uc_norm (u : Bool) : (starRingEnd ℂ) (uc u) * uc u = 1 := by cases u <;> unfold uc <;> simp

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
theorem rp_ex {E : ℕ → ℕ → V} (hE : ∀ k < 7, ∀ k' < 7, ∀ i < DD (nn k), ∀ j < DD (nn k'), ⟪E k i, E k' j⟫_ℂ = if k = k' ∧ i = j then 1 else 0) (u : ℕ → Bool) (f f' : ℝ) (v v' : ℕ → ℕ → ℤ) :
    FCP.ReducedTrial.rp (exV E (fun k => (f : ℂ) * uc (u k)) v) (exV E (fun k => (f' : ℂ) * uc (u k)) v') = f * f' * (∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), v k j * v' k j : ℤ) := by
  unfold FCP.ReducedTrial.rp; rw [exV_inner E hE]
  have t (k : ℕ) (z : ℤ) : (starRingEnd ℂ) ((f : ℂ) * uc (u k)) * ((f' : ℂ) * uc (u k)) * (z : ℂ) = ((f * f' : ℝ) : ℂ) * (z : ℂ) := by
    rw [map_mul, Complex.conj_ofReal]; push_cast; linear_combination ((f : ℂ) * f' * (z : ℂ)) * uc_norm (u k)
  simp only [t]
  rw [← mul_sum]
  have s : (∑ k ∈ range 7, ((∑ j ∈ range (DD (nn k)), v k j * v' k j : ℤ) : ℂ)) = (((∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), v k j * v' k j : ℤ) : ℝ) : ℂ) := by push_cast; rfl
  rw [s, ← Complex.ofReal_mul]
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
theorem rp_sv {E : (Fin 4 → B2) → V} (hE : ∀ τ τ', ⟪E τ, E τ'⟫_ℂ = if τ = τ' then 1 else 0) {κ : ℕ → Bool} (f f' : ℝ) {O O' : Fin 2 → ℕ → ℕ → ℤ} (h1 : ∀ h, ∀ k < 6, ∀ j < DD (np k), O h k j ≠ 0 → Vd h k j)
    (h2 : ∀ h, ∀ k < 6, ∀ j < DD (np k), O' h k j ≠ 0 → Vd h k j) :
    FCP.ReducedTrial.rp ((f : ℂ) • SV E κ O) ((f' : ℂ) • SV E κ O') = f * f' * (∑ h : Fin 2, ∑ k ∈ range 6, ∑ j ∈ range (DD (np k)), O h k j * O' h k j : ℤ) := by
  unfold FCP.ReducedTrial.rp
  rw [inner_smul_left, inner_smul_right, SV_inner hE h1 h2, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
  generalize (∑ h : Fin 2, ∑ k ∈ range 6, ∑ j ∈ range (DD (np k)), O h k j * O' h k j : ℤ) = q
  have z : ((q : ℤ) : ℂ) = (((q : ℤ) : ℝ) : ℂ) := by push_cast; rfl
  rw [z, ← Complex.ofReal_mul]
  simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
end Generic

def FA (u : ℕ → Bool) (f : ℝ) (w : Fermion 2) (A : Ar) : Prop := ∃ v, w = exV bs (fun k => (f : ℂ) * uc (u k)) v ∧ ∀ k < 7, St k 49 (v k) (A k)
def RA (u : ℕ → Bool) (f : ℝ) (w : Fermion 2) (A : Ar) : Prop := ∃ v, w = exV bs (fun k => (f : ℂ) * uc (u k)) v ∧ ∀ k < 7, Rev k (2 ^ 49) (v k) (A k)
def dd1 (A R : Ar) : ℤ := dw 0 (A 0) (R 0) + (dw 1 (A 1) (R 1) + (dw 2 (A 2) (R 2) + (dw 3 (A 3) (R 3) + (dw 4 (A 4) (R 4) + (dw 5 (A 5) (R 5) + dw 6 (A 6) (R 6))))))
theorem fa_rp {u : ℕ → Bool} {f f' : ℝ} {w w' : Fermion 2} {A A' : Ar} (h : FA u f w A) (h' : RA u f' w' A') : rp w w' = f * f' * (dd1 A A' : ℤ) := by
  obtain ⟨v, rfl, a⟩ := h
  obtain ⟨v', rfl, a'⟩ := h'
  rw [rp_ex bs_orth]
  have t : (∑ k ∈ range 7, ∑ j ∈ range (DD (nn k)), v k j * v' k j) = ∑ k ∈ range 7, dw k (A k) (A' k) := sum_congr rfl fun k hk => dw_rep (mem_range.mp hk) (a k (mem_range.mp hk)) (a' k (mem_range.mp hk))
  have s : ∑ k ∈ range 7, dw k (A k) (A' k) = dd1 A A' := by unfold dd1; simp only [sum_range_succ, sum_range_zero, zero_add]; ring
  rw [t, s]

theorem Eb_orth (τ τ' : Fin 4 → B2) : ⟪Eb τ, Eb τ'⟫_ℂ = if τ = τ' then 1 else 0 := by
  unfold Eb; rw [ew'_inner]
  by_cases h : τ = τ'
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right fun e => h (cf4_inj e)]
def F2 (κ : ℕ → Bool) (f : ℝ) (w : Fermion 2) (A : Ar) : Prop :=
  ∃ O : Fin 2 → ℕ → ℕ → ℤ, w = (f : ℂ) • SV Eb κ O ∧ (∀ h, ∀ k < 6, ∀ j < DD (np k), O h k j ≠ 0 → Vd h k j) ∧ ∀ h : Fin 2, ∀ k < 6, St (kk k) 49 (O h k) (A (6 * h.val + k))
def R2 (κ : ℕ → Bool) (f : ℝ) (w : Fermion 2) (A : Ar) : Prop :=
  ∃ O : Fin 2 → ℕ → ℕ → ℤ, w = (f : ℂ) • SV Eb κ O ∧ (∀ h, ∀ k < 6, ∀ j < DD (np k), O h k j ≠ 0 → Vd h k j) ∧ ∀ h : Fin 2, ∀ k < 6, Rev (kk k) (2 ^ 49) (O h k) (A (6 * h.val + k))
def dd2 (A R : Ar) : ℤ :=
  dw 1 (A 0) (R 0) + (dw 2 (A 1) (R 1) + (dw 3 (A 2) (R 2) + (dw 3 (A 3) (R 3) + (dw 2 (A 4) (R 4) + (dw 1 (A 5) (R 5) +
    (dw 1 (A 6) (R 6) + (dw 2 (A 7) (R 7) + (dw 3 (A 8) (R 8) + (dw 3 (A 9) (R 9) + (dw 2 (A 10) (R 10) + dw 1 (A 11) (R 11)))))))))))
theorem f2_rp {κ : ℕ → Bool} {f f' : ℝ} {w w' : Fermion 2} {A A' : Ar} (h : F2 κ f w A) (h' : R2 κ f' w' A') : rp w w' = f * f' * (dd2 A A' : ℤ) := by
  obtain ⟨O, rfl, s, a⟩ := h
  obtain ⟨O', rfl, s', a'⟩ := h'
  have t (h : Fin 2) (k : ℕ) (hk : k < 6) : ∑ j ∈ range (DD (np k)), O h k j * O' h k j = dw (kk k) (A (6 * h.val + k)) (A' (6 * h.val + k)) := by
    have e := (kk_ok k hk).2
    rw [← e]; exact dw_rep (kk_ok k hk).1 (a h k hk) (a' h k hk)
  have q : (∑ h : Fin 2, ∑ k ∈ range 6, ∑ j ∈ range (DD (np k)), O h k j * O' h k j : ℤ) = dd2 A A' := by
    rw [sum_congr rfl fun h _ => sum_congr rfl fun k hk => t h k (mem_range.mp hk), Fin.sum_univ_two]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    unfold dd2
    change dw 1 (A 0) (A' 0) + dw 2 (A 1) (A' 1) + dw 3 (A 2) (A' 2) + dw 3 (A 3) (A' 3) + dw 2 (A 4) (A' 4) + dw 1 (A 5) (A' 5) +
      (dw 1 (A 6) (A' 6) + dw 2 (A 7) (A' 7) + dw 3 (A 8) (A' 8) + dw 3 (A 9) (A' 9) + dw 2 (A 10) (A' 10) + dw 1 (A 11) (A' 11)) = _
    ring
  rw [rp_sv Eb_orth f f' s s', q]

/-! ### Vectors on arrays -/
def nf : ℕ → Bool := fun _ => false
theorem bs_Eb (k j : ℕ) : bs k j = Eb fun b => stt k (dgt (nn k) b j) := rfl
theorem ex_lvl (k : ℕ) (v : ℕ → ℤ) : ex (bs k) (DD (nn k)) v = lvl Eb k v := rfl
theorem av_lvl (r c : ℝ) (v : ℕ → ℕ → ℤ) : av bs r c v = ((r * c : ℝ) : ℂ) • ∑ K ∈ range 7, lvl Eb K (v K) := by
  unfold av exV; rw [smul_sum, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [ex_lvl, ← Complex.coe_smul, smul_smul]; push_cast; rfl
theorem av_exV (r c : ℝ) (v : ℕ → ℕ → ℤ) : av bs r c v = exV bs (fun k => ((r * c : ℝ) : ℂ) * uc (nf k)) v := by
  unfold av exV; rw [smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.coe_smul, smul_smul]; congr 1; unfold nf uc; push_cast; simp
/-- The numbered bilinears on the block basis. -/
theorem Q1_col : ∀ o < 27, Col1 Eb (Q1 th o) (qd o) := fun o _ τ => by unfold Q1; rw [Ql_apply]; exact one_terms (qd o) τ
theorem Q2_col : Col Eb (Q2 th) := fun o κ τ h => by unfold Q2; rw [Ql_apply]; exact col_terms o κ τ h
theorem QA_smul (Q : ℕ → Fermion 2 →ₗ[ℂ] Fermion 2) (c : ℂ) (w : Fermion 2) : ∀ L : QL, QA Q L (c • w) = c • QA Q L w
  | [] => by rw [QA_nil, QA_nil, smul_zero]
  | e :: L => by rw [QA_cons, QA_cons, QA_smul Q c w L, map_smul, smul_add, ← Complex.coe_smul, ← Complex.coe_smul, smul_comm]
theorem QA_sum (Q : ℕ → Fermion 2 →ₗ[ℂ] Fermion 2) {ι : Type*} (s : Finset ι) (f : ι → Fermion 2) : ∀ L : QL, QA Q L (∑ i ∈ s, f i) = ∑ i ∈ s, QA Q L (f i)
  | [] => by simp [QA_nil]
  | e :: L => by simp only [QA_cons]; rw [QA_sum Q s f L, map_sum, smul_sum, sum_add_distrib]
theorem LQ_smul (Q : O3 → Fermion 2 →ₗ[ℂ] Fermion 2) (c : ℂ) (w : Fermion 2) (L : OL) : LQ Q L (c • w) = c • LQ Q L w := by
  unfold LQ; rw [FCP.TwoCol.list_smul]; refine congrArg List.sum (List.map_congr_left fun e _ => ?_); rw [map_smul, smul_comm]
/-- **A list on a core.** -/
theorem on_vec {L : QL} {u : ℕ → Bool} (hL : okU L u) (a : Co2) (X : Fin 3 → ℤ) :
    QA (Q1 th) L (crC a (Lp (rX X))) = exV bs (fun k => ((2 * (rN * cN a) : ℝ) : ℂ) * uc (u k)) fun k => oV L k (ca a X k) := by
  rw [cr_av, av_lvl, QA_smul, QA_sum, smul_sum]
  unfold exV; refine sum_congr rfl fun k hk => ?_
  rw [QA_lvl Eb (Q1 th) hL Q1_col (mem_range.mp hk), ex_lvl, smul_smul]; congr 1; push_cast; ring
/-- Units of a list, checked. -/
def okUb (L : QL) (u : ℕ → Bool) : Bool := L.all fun e => Nat.blt e.2 27 && al7 fun k => qu e.2 k == u k
theorem okUb_get {L : QL} {u : ℕ → Bool} (h : okUb L u = true) : okU L u := fun e he => by
  have t := List.all_eq_true.mp h e he; rw [Bool.and_eq_true] at t
  exact ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true t.1), fun k hk => eq_of_beq (al7_get t.2 k hk)⟩
def onC (L : QL) (u : ℕ → Bool) (C R : Ar) : Bool := okUb L u && al7 fun k => o1B L 46 k (C k) (R k)
theorem on_F {L : QL} {u : ℕ → Bool} {a : Co2} {X : Fin 3 → ℤ} {C R : Ar} (h : StA (ca a X) C) (c : onC L u C R = true) : FA u (2 * (rN * cN a)) (QA (Q1 th) L (crC a (Lp (rX X)))) R := by
  unfold onC at c; rw [Bool.and_eq_true] at c
  exact ⟨_, on_vec (okUb_get c.1) a X, fun k hk => o1_rep hk (by decide) (h k hk) (al7_get c.2 k hk)⟩
theorem st_49 {k : ℕ} {v : ℕ → ℤ} {A : ℕ} (h : St k 46 v A) : St k 49 v A := rep_mono h (Nat.pow_le_pow_right (by norm_num) (by decide))
theorem dg_F {a : Co2} {X : Fin 3 → ℤ} {j : Fin 3} {A : Ar} (h : StA (dy a.1 X j a.2) A) : FA nf (rN * cN a) (fderiv ℝ (crC a) (Lp (rX X)) (e_ (sp j) j)) A :=
  ⟨_, (cr_dy a.1 X j a.2).trans (av_exV _ _ _), fun k hk => st_49 (h k hk)⟩
theorem mx_F {a : Co2} {X : Fin 3 → ℤ} {d c : Fin 3} {A A' R : Ar} (h : StA (dy a.1 X c a.2) A) (h' : StA (dy a.1 X d a.2) A') (t : cmC (fun _ => 1) (fun _ => -1) A A' R = true) :
    FA nf (rN * cN a) (fderiv ℝ (crC a) (Lp (rX X)) (e_ (sp c) c) - fderiv ℝ (crC a) (Lp (rX X)) (e_ (sp d) d)) R := by
  refine ⟨_, ?_, fun k hk => st_49 (h.cmk h' t k hk)⟩
  have e1 := (cr_dy a.1 X c a.2); have e2 := (cr_dy a.1 X d a.2)
  unfold dP at e1 e2
  refine (congrArg₂ (· - ·) e1 e2).trans ?_
  rw [← av_exV, sub_eq_add_neg, ← neg_one_smul ℝ (av bs rN (cN (a.1, a.2)) (dy a.1 X d a.2)), av_smul, neg_one_mul, av_neg, av_add]
  exact av_congr _ _ fun k _ => funext fun i => by ring

/-! ### The spare row -/
def okKb (L : OL) (κ : ℕ → Bool) : Bool := L.all fun e => al7 fun K => kp (oi e.2) K == κ K
def al12 (f : Fin 2 → ℕ → Bool) : Bool := (f 0 0 && (f 0 1 && (f 0 2 && (f 0 3 && (f 0 4 && f 0 5))))) && (f 1 0 && (f 1 1 && (f 1 2 && (f 1 3 && (f 1 4 && f 1 5)))))
theorem all6 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ k < 6, P k := by intro k hk; interval_cases k <;> assumption
theorem al12_get {f : Fin 2 → ℕ → Bool} (h : al12 f = true) : ∀ i, ∀ k < 6, f i k = true := by
  unfold al12 at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨a0, a1, a2, a3, a4, a5⟩, b0, b1, b2, b3, b4, b5⟩ := h
  intro i; fin_cases i
  · exact all6 (P := fun k => f 0 k = true) a0 a1 a2 a3 a4 a5
  · exact all6 (P := fun k => f 1 k = true) b0 b1 b2 b3 b4 b5
/-- The check of one half and one level. -/
def tw1 (L : OL) (κ : ℕ → Bool) (C R : Ar) (h : Fin 2) (k : ℕ) : Bool := spB h k L (κ k) (κ (k + 1)) (C k) (C (k + 1)) (R (6 * h.val + k))
theorem all12 {P : Fin 2 → ℕ → Prop} (a0 : P 0 0) (a1 : P 0 1) (a2 : P 0 2) (a3 : P 0 3) (a4 : P 0 4) (a5 : P 0 5) (b0 : P 1 0) (b1 : P 1 1) (b2 : P 1 2) (b3 : P 1 3) (b4 : P 1 4) (b5 : P 1 5) : ∀ i, ∀ k < 6, P i k := by
  intro i; fin_cases i
  · exact all6 (P := P 0) a0 a1 a2 a3 a4 a5
  · exact all6 (P := P 1) b0 b1 b2 b3 b4 b5
theorem tw_F {L : OL} {κ : ℕ → Bool} {a : Co2} {X : Fin 3 → ℤ} {C R : Ar} (h : StA (ca a X) C) (u : okKb L κ = true) (c : ∀ i, ∀ k < 6, tw1 L κ C R i k = true) : F2 κ (2 * (rN * cN a)) (LQ (Q2 th) L (crC a (Lp (rX X)))) R := by
  have hL : okK L κ := fun e he K hK => eq_of_beq (al7_get (List.all_eq_true.mp u e he) K hK)
  have o (i : Fin 2) (k : ℕ) (hk : k < 6) := sp_out (E := Eb) hk (h k (by omega)) (h (k + 1) (by omega)) (c i k hk)
  choose O o1 o2 o3 using o
  let O' : Fin 2 → ℕ → ℕ → ℤ := fun i k => if hk : k < 6 then O i k hk else fun _ => 0
  have e (i k) (hk : k < 6) : O' i k = O i k hk := dite_eq_left hk
  refine ⟨O', ?_, fun i k hk j hj => by rw [e i k hk]; exact o2 i k hk j hj, fun i k hk => by rw [e i k hk]; exact o1 i k hk⟩
  rw [cr_av, av_lvl, LQ_smul, two_sum Eb (Q2 th) Q2_col hL, smul_smul]
  have f : (((rN * cN a : ℝ) : ℂ) * 2) = ((2 * (rN * cN a) : ℝ) : ℂ) := by push_cast; ring
  rw [f]; congr 1
  unfold SV; exact sum_congr rfl fun i _ => sum_congr rfl fun k hk => by
    have hk := mem_range.mp hk
    rw [o3 i k hk, e i k hk]

/-- Reversed arrays. -/
def rvC (A R : Ar) : Bool := al7 fun k => Nat.beq (rvv k (A k)) (R k)
def rvC2 (A R : Ar) : Bool := al12 fun h k => Nat.beq (rvv (kk k) (A (6 * h.val + k))) (R (6 * h.val + k))
theorem st_rev {k : ℕ} (hk : k < 7) {v : ℕ → ℤ} {A R : ℕ} (h : St k 49 v A) (e : Nat.beq (rvv k A) R = true) : Rev k (2 ^ 49) v R := Nat.eq_of_beq_eq_true e ▸ rvv_rev hk h (by decide)
theorem F_R {u : ℕ → Bool} {f : ℝ} {w : Fermion 2} {A R : Ar} (h : FA u f w A) (c : rvC A R = true) : RA u f w R := by
  obtain ⟨v, e, a⟩ := h
  exact ⟨v, e, fun k hk => st_rev hk (a k hk) (al7_get c k hk)⟩
theorem F2_R {κ : ℕ → Bool} {f : ℝ} {w : Fermion 2} {A R : Ar} (h : F2 κ f w A) (c : rvC2 A R = true) : R2 κ f w R := by
  obtain ⟨O, e, s, a⟩ := h
  exact ⟨O, e, s, fun i k hk => st_rev (kk_ok k hk).1 (a i k hk) (al12_get c i k hk)⟩

/-! ### Items -/
def uL (L : QL) : ℕ → Bool := qu (L.headD (0, 0)).2
def κL (L : OL) : ℕ → Bool := kp (oi (L.headD (0, (0, 0, 0))).2)
/-- The right vector of an item, stored. -/
def FT (a : Co2) (X : Fin 3 → ℤ) (A : Ar) : It → Prop
  | .dg _ j _ => FA nf (rN * cN a) (fderiv ℝ (crC a) (Lp (rX X)) (e_ (sp j) j)) A
  | .on _ _ L _ => FA (uL L) (2 * (rN * cN a)) (QA (Q1 th) L (crC a (Lp (rX X)))) A
  | .mx d c _ => FA nf (rN * cN a) (fderiv ℝ (crC a) (Lp (rX X)) (e_ (sp c) c) - fderiv ℝ (crC a) (Lp (rX X)) (e_ (sp d) d)) A
  | .tw _ _ L _ => F2 (κL L) (2 * (rN * cN a)) (LQ (Q2 th) L (crC a (Lp (rX X)))) A
/-- The same, reversed. -/
def RT (a : Co2) (X : Fin 3 → ℤ) (A : Ar) : It → Prop
  | .dg _ j _ => RA nf (rN * cN a) (fderiv ℝ (crC a) (Lp (rX X)) (e_ (sp j) j)) A
  | .on _ _ L _ => RA (uL L) (2 * (rN * cN a)) (QA (Q1 th) L (crC a (Lp (rX X)))) A
  | .mx d c _ => RA nf (rN * cN a) (fderiv ℝ (crC a) (Lp (rX X)) (e_ (sp c) c) - fderiv ℝ (crC a) (Lp (rX X)) (e_ (sp d) d)) A
  | .tw _ _ L _ => R2 (κL L) (2 * (rN * cN a)) (LQ (Q2 th) L (crC a (Lp (rX X)))) A
/-- The left vector with the correction operator. -/
def FB (a : Co2) (X : Fin 3 → ℤ) (A : Ar) : It → Prop
  | .dg _ _ B => FA nf (2 * (rN * cN a)) (QA (Q1 th) B (crC a (Lp (rX X)))) A
  | .on _ _ L B => FA (uL L) (2 * (rN * cN a)) (QA (Q1 th) B (crC a (Lp (rX X)))) A
  | .mx _ _ B => FA nf (2 * (rN * cN a)) (QA (Q1 th) B (crC a (Lp (rX X)))) A
  | .tw _ _ L B => F2 (κL L) (2 * (rN * cN a)) (LQ (Q2 th) B (crC a (Lp (rX X)))) A
def dI (A R : Ar) : It → ℤ | .tw .. => dd2 A R | _ => dd1 A R
def cT : It → ℚ | .dg m _ _ => m | .on m r _ _ => 2 * m / r ^ 2 | .mx .. => 1 / 2 | .tw m r _ _ => 4 * m / r ^ 2
def cB : It → ℚ | .dg m _ _ => -2 * m | .on m r _ _ => -2 * m / r | .mx .. => -1 | .tw m r _ _ => 4 * m / r

theorem tI_num {a b : Co2} {X : Fin 3 → ℤ} {A R : Ar} : ∀ {i : It}, FT a X A i → RT b X R i → tI th (crC a) (crC b) (Lp (rX X)) i = cN a * cN b / 8072064 * (cT i * (dI A R i : ℤ) : ℚ)
  | .dg m j B, h, h' => by
    have e := fa_rp h h'; unfold tI cT dI; dsimp only; rw [e]; push_cast; linear_combination ((m : ℝ) * cN a * cN b * (dd1 A R : ℤ)) * rN_sq
  | .on m r L B, h, h' => by
    have e := fa_rp h h'; unfold tI cT dI; dsimp only; rw [e]; push_cast; linear_combination ((m : ℝ) / (2 * r ^ 2) * 4 * cN a * cN b * (dd1 A R : ℤ)) * rN_sq
  | .mx d c B, h, h' => by
    have e := fa_rp h h'; unfold tI cT dI; dsimp only; rw [e]; push_cast; linear_combination ((1 / 2 : ℝ) * cN a * cN b * (dd1 A R : ℤ)) * rN_sq
  | .tw m r L B, h, h' => by
    have e := f2_rp h h'; unfold tI cT dI; dsimp only; rw [e]; push_cast; linear_combination ((m : ℝ) / r ^ 2 * 4 * cN a * cN b * (dd2 A R : ℤ)) * rN_sq
theorem bI_num {a b : Co2} {X : Fin 3 → ℤ} {A R : Ar} : ∀ {i : It}, FB a X A i → RT b X R i → bI th (crC a) (crC b) (Lp (rX X)) i = cN a * cN b / 8072064 * (cB i * (dI A R i : ℤ) : ℚ)
  | .dg m j B, h, h' => by
    have e := fa_rp h h'; unfold bI cB dI; dsimp only; rw [e]; push_cast; linear_combination (-(m : ℝ) * 2 * cN a * cN b * (dd1 A R : ℤ)) * rN_sq
  | .on m r L B, h, h' => by
    have e := fa_rp h h'; unfold bI cB dI; dsimp only; rw [e]; push_cast; linear_combination (-(m : ℝ) / (2 * r) * 4 * cN a * cN b * (dd1 A R : ℤ)) * rN_sq
  | .mx d c B, h, h' => by
    have e := fa_rp h h'; unfold bI cB dI; dsimp only; rw [e]; push_cast; linear_combination (-(1 : ℝ) * cN a * cN b * (dd1 A R : ℤ)) * rN_sq
  | .tw m r L B, h, h' => by
    have e := f2_rp h h'; unfold bI cB dI; dsimp only; rw [e]; push_cast; linear_combination ((m : ℝ) / r * 4 * cN a * cN b * (dd2 A R : ℤ)) * rN_sq

/-! ### A point -/
/-- A property of all items, with their positions. -/
def Alln (P : Ar → It → Prop) (A : ℕ → Ar) : ℕ → List It → Prop
  | _, [] => True
  | n, i :: L => P (A n) i ∧ Alln P A (n + 1) L
def sumI (c : It → ℚ) (A R : ℕ → Ar) : ℕ → List It → ℚ
  | _, [] => 0
  | n, i :: L => c i * (dI (A n) (R n) i : ℤ) + sumI c A R (n + 1) L
theorem sT_num {a b : Co2} {X : Fin 3 → ℤ} {A R : ℕ → Ar} : ∀ (n : ℕ) (L : List It), Alln (FT a X) A n L → Alln (RT b X) R n L → sT th (crC a) (crC b) (Lp (rX X)) L = cN a * cN b / 8072064 * (sumI cT A R n L : ℚ)
  | _, [], _, _ => by unfold sumI; rw [sT_nil]; push_cast; ring
  | n, i :: L, h, h' => by unfold sumI; rw [sT_cons, tI_num h.1 h'.1, sT_num (n + 1) L h.2 h'.2]; push_cast; ring
theorem sB_num {a b : Co2} {X : Fin 3 → ℤ} {A R : ℕ → Ar} : ∀ (n : ℕ) (L : List It), Alln (FB a X) A n L → Alln (RT b X) R n L → sB th (crC a) (crC b) (Lp (rX X)) L = cN a * cN b / 8072064 * (sumI cB A R n L : ℚ)
  | _, [], _, _ => by unfold sumI; rw [sB_nil]; push_cast; ring
  | n, i :: L, h, h' => by unfold sumI; rw [sB_cons, bI_num h.1 h'.1, sB_num (n + 1) L h.2 h'.2]; push_cast; ring
/-- The kernel comparison of one pair at one point. -/
def okS (c : It → ℚ) (a b : Co2) (X : P3) (L : List It) (A R : ℕ → Ar) (Q : Poly) : Bool := FCP.DirTables.evn a b && decide (FCP.DirTables.cq a b * sumI c A R 0 L / 8072064 = FCP.DirTables.evq Q X)
/-- The totals of all pairs of fields at the point. -/
def Tot' (X : Fin 3 → ℤ) (L : List It) : Prop := ∀ a b : Co2, Tot th (crC a) (crC b) X L
/-- **`τ` at an integer point.** -/
theorem tt_at {a b : Co2} {x y z : ℤ} {L : List It} {A R : ℕ → Ar} {Q : Poly} (T : Tot' ![x, y, z] L) (h : Alln (FT a ![x, y, z]) A 0 L) (h' : Alln (RT b ![x, y, z]) R 0 L)
    (c : okS cT a b (x, y, z) L A R Q = true) : tt a b (lit (rv (x, y, z))) = FCP.PotOp.evp Q (lit (rv (x, y, z))) := by
  unfold okS at c; rw [Bool.and_eq_true] at c
  rw [FCP.DirTables.evq_eq, ← of_decide_eq_true c.2, FCP.DirTables.rv_rX, tt_pt, (T a b).1, sT_num 0 L h h', FCP.DirTables.cN_even c.1]; push_cast; ring
/-- **`β` at an integer point.** -/
theorem bb_at {a b : Co2} {x y z : ℤ} {L : List It} {A R : ℕ → Ar} {Q : Poly} (T : Tot' ![x, y, z] L) (h : Alln (FB a ![x, y, z]) A 0 L) (h' : Alln (RT b ![x, y, z]) R 0 L)
    (c : okS cB a b (x, y, z) L A R Q = true) : bb a b (lit (rv (x, y, z))) = FCP.PotOp.evp Q (lit (rv (x, y, z))) := by
  unfold okS at c; rw [Bool.and_eq_true] at c
  rw [FCP.DirTables.evq_eq, ← of_decide_eq_true c.2, FCP.DirTables.rv_rX, bb_pt, (T a b).2, sB_num 0 L h h', FCP.DirTables.cN_even c.1]; push_cast; ring

#print axioms tt_at
#print axioms bb_at
#print axioms tw_F
#print axioms on_F
end
end FCP.ItemNum
