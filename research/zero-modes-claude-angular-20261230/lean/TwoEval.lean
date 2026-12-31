import TwoSum
import DirEval

/-! LOCAL CANDIDATE, not qualified. Packed evaluation of the two-block bilinears.

`pd4`: four digits in another base. `cX`, `cY`, `cO`: the arrays `XX`, `YY` and their sum. `spB`: one Boolean check of a stored array: bounds, value, and the
support condition `D4` (valid digits, parity), which makes the phases of the two contributions equal. **`sp_out`**: the image of a vector is given by the
stored arrays, both contributions included. **`sp_dot`**: its inner products are integer sums. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.TwoCol
noncomputable section
open FCP.PackedColumns FCP.BlockForm FCP.DigitArrays FCP.PackOps
open FCP.BlockArrays (nn nn_pos stt stt_inj sB sB_pos dgt dgt_lt DD enc enc_dig enc_all par W B St tg)
open FCP.TwoTab
open Finset

/-! ### Another base -/
def pd1 (n N X : ℕ) : ℕ := fil N n 1 X
def pd2 (n N X : ℕ) : ℕ := fil N n (1 * N) (spr (pd1 n N) (1 * n) (1 * N) X n)
def pd3 (n N X : ℕ) : ℕ := fil N n (1 * N * N) (spr (pd2 n N) (1 * n * n) (1 * N * N) X n)
def pd4 (n N X : ℕ) : ℕ := bif Nat.beq n N then X else fil N n (1 * N * N * N) (spr (pd3 n N) (1 * n * n * n) (1 * N * N * N) X n)
def fv1 (n : ℕ) (u : ℕ → ℤ) (j : ℕ) : ℤ := if j < n then u j else 0
def fv2 (n N : ℕ) : (ℕ → ℤ) → ℕ → ℤ := spv n (1 * n) (1 * N) (fv1 n)
def fv3 (n N : ℕ) : (ℕ → ℤ) → ℕ → ℤ := spv n (1 * n * n) (1 * N * N) (fv2 n N)
def fv4 (n N : ℕ) : (ℕ → ℤ) → ℕ → ℤ := spv n (1 * n * n * n) (1 * N * N * N) (fv3 n N)

theorem spv_out {n s s' : ℕ} (f) (u : ℕ → ℤ) (hs : 0 < s') (j : ℕ) (h : n * s' ≤ j) : spv n s s' f u j = 0 := by
  unfold spv; exact ite_eq_right (not_lt.mpr ((Nat.le_div_iff_mul_le hs).mpr h))
theorem pd4_rep {n N m X : ℕ} {v : ℕ → ℤ} (hn : 0 < n) (h : n ≤ N) (hm : m ≤ 2 ^ B) (r : Rep W (DD n) (2 ^ B) m v X) : Rep W (DD N) (2 ^ B) m (pdv n N v) (pd4 n N X) := by
  have hN := hn.trans_le h
  by_cases e : n = N
  · subst e
    unfold pd4; rw [show Nat.beq n n = true from Nat.beq_refl n]
    refine rep_congr r fun j hj => ?_
    unfold pdv; rw [ite_eq_left fun b => dgt_lt hn b j, ← enc_all hn hj]
  · have ne : Nat.beq n N = false := by cases c : Nat.beq n N; rfl; exact absurd (Nat.eq_of_beq_eq_true c) e
    have s1 (u : ℕ → ℤ) (Y : ℕ) (k : Rep W (1 * n) (2 ^ B) m u Y) : Rep W (1 * N) (2 ^ B) m (fv1 n u) (pd1 n N Y) := by
      have a : Rep W (n * 1) (2 ^ B) m (fv1 n u) Y := by
        rw [mul_one]; rw [one_mul] at k
        exact rep_congr k fun j hj => ite_eq_left hj
      have := fil_rep (n' := N) one_pos h a fun j h1 _ => ite_eq_right (by omega)
      rw [mul_one] at this; rw [one_mul]; exact this
    have st {s s' : ℕ} (hs : 0 < s') {f : (ℕ → ℤ) → ℕ → ℤ} {g : ℕ → ℕ} (hg : ∀ (u : ℕ → ℤ) (Y : ℕ), Rep W s (2 ^ B) m u Y → Rep W s' (2 ^ B) m (f u) (g Y)) (u : ℕ → ℤ) (Y : ℕ)
        (k : Rep W (s * n) (2 ^ B) m u Y) : Rep W (s' * N) (2 ^ B) m (spv n s s' f u) (fil N n s' (spr g s s' Y n)) := by
      rw [mul_comm] at k ⊢
      exact fil_rep hs h (spr_rep hs hm k hg) fun j h1 _ => spv_out f u hs j h1
    have s2 := st (s := 1 * n) (s' := 1 * N) (by positivity) s1
    have s3 := st (s := 1 * n * n) (s' := 1 * N * N) (by positivity) s2
    have s4 := st (s := 1 * n * n * n) (s' := 1 * N * N * N) (by positivity) s3
    unfold pd4; rw [ne]
    refine rep_congr (s4 v X r) fun j hj => ?_
    change pdv n N v j = fv4 n N v j
    have d0 : dgt N 0 j = j / (1 * N * N * N) := by
      unfold dgt; exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (show j < 1 * N * N * N * N from hj))
    have d1 : dgt N 1 j = j % (1 * N * N * N) / (1 * N * N) := by
      unfold dgt; change j / (1 * N * N) % N = _
      rw [show 1 * N * N * N = (1 * N * N) * N by ring, Nat.mod_mul_right_div_self]
    have d2 : dgt N 2 j = j % (1 * N * N * N) % (1 * N * N) / (1 * N) := by
      unfold dgt; change j / (1 * N) % N = _
      rw [Nat.mod_mod_of_dvd _ (Dvd.intro N rfl), show 1 * N * N = (1 * N) * N by ring, Nat.mod_mul_right_div_self]
    have d3 : dgt N 3 j = j % (1 * N * N * N) % (1 * N * N) % (1 * N) := by
      unfold dgt; change j / 1 % N = _
      rw [Nat.div_one, Nat.mod_mod_of_dvd _ (show 1 * N ∣ 1 * N * N from Dvd.intro N rfl), Nat.mod_mod_of_dvd _ (show 1 * N ∣ 1 * N * N * N from Dvd.intro (N * N) (by ring)), one_mul]
    unfold pdv fv4 fv3 fv2 fv1 spv
    have q : (∀ b, dgt N b j < n) ↔ dgt N 0 j < n ∧ dgt N 1 j < n ∧ dgt N 2 j < n ∧ dgt N 3 j < n := ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun h b => by fin_cases b <;> [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]⟩
    simp only [q, enc]
    rw [d0, d1, d2, d3]
    by_cases c0 : j / (1 * N * N * N) < n
    · by_cases c1 : j % (1 * N * N * N) / (1 * N * N) < n
      · by_cases c2 : j % (1 * N * N * N) % (1 * N * N) / (1 * N) < n
        · by_cases c3 : j % (1 * N * N * N) % (1 * N * N) % (1 * N) < n
          · rw [ite_eq_left ⟨c0, c1, c2, c3⟩, ite_eq_left c0, ite_eq_left c1, ite_eq_left c2, ite_eq_left c3]; congr 1; ring
          · rw [ite_eq_right fun h => c3 h.2.2.2, ite_eq_left c0, ite_eq_left c1, ite_eq_left c2, ite_eq_right c3]
        · rw [ite_eq_right fun h => c2 h.2.2.1, ite_eq_left c0, ite_eq_left c1, ite_eq_right c2]
      · rw [ite_eq_right fun h => c1 h.2.1, ite_eq_left c0, ite_eq_right c1]
    · rw [ite_eq_right fun h => c0 h.1, ite_eq_right c0]

/-! ### One stride -/
def pN (N : ℕ) (b : Fin 4) : ℕ := (![1, N, N * N, N * N * N] : Fin 4 → ℕ) b
def g1 (N : ℕ) (b : Fin 4) (T : Tb) (X : ℕ) : ℕ := gap N [(sB N b, pN N b)] (zr (DD N)) [(1, T)] X
theorem g1_ok {k : ℕ} (hk : k < 6) (b : Fin 4) : okS2 (DD (np k)) (np k) [(sB (np k) b, pN (np k) b)] := by
  have h := (np_ok k hk).1
  have s := sB_pos h b
  have : ∀ k < 6, ∀ b : Fin 4, DD (np k) = sB (np k) b * np k * pN (np k) b ∧ pN (np k) b < 2 ^ 20 := by decide +kernel
  intro e he; rw [List.mem_singleton] at he; subst he
  exact ⟨s, (this k hk b).1, (this k hk b).2⟩
theorem g1_rep {k : ℕ} (hk : k < 6) (b : Fin 4) {T : Tb} (hT : okT (np k) T = true) (hw : Nat.ble (mw T.M) 1 = true) {m X : ℕ} {v : ℕ → ℤ} (h : Rep W (DD (np k)) (2 ^ B) m v X) (hm : m ≤ 2 ^ B) :
    Rep W (DD (np k)) (2 ^ B) m (lv T.M (np k) (sB (np k) b) v) (g1 (np k) b T X) := by
  have w : gW [(1, T)] * [(sB (np k) b, pN (np k) b)].length * m ≤ m := by
    have : mw T.M ≤ 1 := Nat.le_of_ble_eq_true hw
    change (1 * mw T.M + 0) * 1 * m ≤ m
    calc _ = mw T.M * m := by ring
      _ ≤ 1 * m := Nat.mul_le_mul_right _ this
      _ = m := one_mul m
  refine rep_congr (gap_rep (np_ok k hk).1 (g1_ok hk b) h hm [(1, T)] (fun e he => by rw [List.mem_singleton] at he; subst he; exact hT) w hm) fun j _ => ?_
  unfold gop sumV; simp

/-! ### Diagonal tables -/
def dq (k i r : ℕ) : ℤ := if r < nn (k + i) then (if ch (stt (k + i) r) = 0 then 1 else -1) else 0
def dr (k i r : ℕ) : ℤ := if r < nn (k + i) ∧ ch (stt (k + i) r) = 1 then 1 else 0
def diaB (k i : ℕ) : Bool := (okT (np k) (dS k i) && (Nat.ble (mw (dS k i).M) 1 && (okT (np k) (dP k i) && Nat.ble (mw (dP k i).M) 1))) &&
  (List.range (np k)).all fun r => decide ((dS k i).M.getD r [] = if dq k i r = 0 then [] else [(r, dq k i r)]) && decide ((dP k i).M.getD r [] = if dr k i r = 0 then [] else [(r, dr k i r)])
theorem diaB_ok : ∀ k < 6, ∀ i < 2, diaB k i = true := by decide +kernel
theorem dia_ok (k : ℕ) (hk : k < 6) (i : ℕ) (hi : i < 2) : (okT (np k) (dS k i) = true ∧ Nat.ble (mw (dS k i).M) 1 = true ∧ okT (np k) (dP k i) = true ∧ Nat.ble (mw (dP k i).M) 1 = true) ∧
    ∀ r < np k, (dS k i).M.getD r [] = (if dq k i r = 0 then [] else [(r, dq k i r)]) ∧ (dP k i).M.getD r [] = (if dr k i r = 0 then [] else [(r, dr k i r)]) := by
  have h := diaB_ok k hk i hi
  unfold diaB at h; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨h.1, fun r hr => ?_⟩
  have := List.all_eq_true.mp h.2 r (List.mem_range.mpr hr)
  rw [Bool.and_eq_true] at this
  exact ⟨of_decide_eq_true this.1, of_decide_eq_true this.2⟩
theorem lv_dia {M : Mat} {N s j : ℕ} {c : ℤ} (hN : 0 < N) (v : ℕ → ℤ) (h : M.getD (j / s % N) [] = if c = 0 then [] else [(j / s % N, c)]) : lv M N s v j = c * v j := by
  unfold lv; rw [h]
  have l : j / s % N * s ≤ j := (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)
  split_ifs with z
  · rw [z, zero_mul]; rfl
  · unfold rowV; rw [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]; dsimp only; rw [Nat.sub_add_cancel l]
theorem lv_dS {k i : ℕ} (hk : k < 6) (hi : i < 2) (b : Fin 4) (v : ℕ → ℤ) (j : ℕ) : lv (dS k i).M (np k) (sB (np k) b) v j = dq k i (dgt (np k) b j) * v j :=
  lv_dia (np_ok k hk).1 v (((dia_ok k hk i hi).2 _ (Nat.mod_lt _ (np_ok k hk).1)).1)
theorem lv_dP {k i : ℕ} (hk : k < 6) (hi : i < 2) (b : Fin 4) (v : ℕ → ℤ) (j : ℕ) : lv (dP k i).M (np k) (sB (np k) b) v j = dr k i (dgt (np k) b j) * v j :=
  lv_dia (np_ok k hk).1 v (((dia_ok k hk i hi).2 _ (Nat.mod_lt _ (np_ok k hk).1)).2)

/-- The support operator: valid digits with the sign of the parity. `i b` is the raised level of block `b`. -/
def lb (h : Fin 2) (b : Fin 4) : ℕ := if b = b0 h ∨ b = b1 h then 1 else 0
theorem lb_lt (h b) : lb h b < 2 := by unfold lb; split_ifs <;> decide
def dD (h : Fin 2) (k X : ℕ) : ℕ := g1 (np k) 0 (dS k (lb h 0)) (g1 (np k) 1 (dS k (lb h 1)) (g1 (np k) 2 (dS k (lb h 2)) (g1 (np k) 3 (dS k (lb h 3)) X)))
def qD (h : Fin 2) (k j : ℕ) : ℤ := dq k (lb h 0) (dgt (np k) 0 j) * (dq k (lb h 1) (dgt (np k) 1 j) * (dq k (lb h 2) (dgt (np k) 2 j) * dq k (lb h 3) (dgt (np k) 3 j)))
theorem dD_rep (h : Fin 2) {k : ℕ} (hk : k < 6) {m X : ℕ} {v : ℕ → ℤ} (r : Rep W (DD (np k)) (2 ^ B) m v X) (hm : m ≤ 2 ^ B) : Rep W (DD (np k)) (2 ^ B) m (fun j => qD h k j * v j) (dD h k X) := by
  have s (b) {X : ℕ} {v : ℕ → ℤ} (r : Rep W (DD (np k)) (2 ^ B) m v X) := g1_rep hk b (dia_ok k hk _ (lb_lt h b)).1.1 (dia_ok k hk _ (lb_lt h b)).1.2.1 r hm
  refine rep_congr (s 0 (s 1 (s 2 (s 3 r)))) fun j _ => ?_
  rw [lv_dS hk (lb_lt h 0), lv_dS hk (lb_lt h 1), lv_dS hk (lb_lt h 2), lv_dS hk (lb_lt h 3)]; unfold qD; ring
/-- Check of the support: `D v = ± v`. -/
def spD (h : Fin 2) (k : ℕ) (s : Bool) (X : ℕ) : Bool := Nat.beq (dD h k X) (bif s then X else Nat.sub (Nat.mul (Nat.mul 2 (2 ^ B)) (rp W (DD (np k)))) X)
theorem spD_get {h : Fin 2} {k : ℕ} (hk : k < 6) {s : Bool} {m X : ℕ} {v : ℕ → ℤ} (r : Rep W (DD (np k)) (2 ^ B) m v X) (hm : m ≤ 2 ^ B) (c : spD h k s X = true) (j : ℕ) (hj : j < DD (np k)) :
    qD h k j * v j = (bif s then 1 else -1) * v j := by
  have a := dD_rep h hk r hm
  have e := Nat.eq_of_beq_eq_true c
  cases s with
  | true =>
    dsimp only [cond] at e ⊢; rw [e] at a
    rw [one_mul]; exact rep_inj par hm hm a r hj
  | false =>
    dsimp only [cond] at e ⊢; rw [e] at a
    rw [neg_one_mul]; exact rep_inj par hm hm a (rep_neg r par.pos hm) hj

/-! ### The arrays -/
theorem reps_map {D m : ℕ} {α : Type*} (c : α → ℤ) (v : α → ℕ → ℤ) (X : α → ℕ) : ∀ l : List α, (∀ a ∈ l, Rep W D (2 ^ B) m (v a) (X a)) → Reps W D (2 ^ B) m (l.map fun a => (c a, v a)) (l.map fun a => (c a, X a))
  | [], _ => .nil
  | a :: l, h => .cons (h a List.mem_cons_self) (reps_map c v X l fun b hb => h b (List.mem_cons_of_mem _ hb))
theorem lcV_map {α : Type*} (c : α → ℤ) (v : α → ℕ → ℤ) (j : ℕ) : ∀ l : List α, lcV (l.map fun a => (c a, v a)) j = (l.map fun a => c a * v a j).sum
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.map_cons, List.sum_cons, ← lcV_map c v j l]; rfl
abbrev PL (L : OL) : List ((ℤ × O3) × Fin 4) := L.flatMap fun e => (List.finRange 4).map fun p => (e, p)
theorem PL_sum (L : OL) (f : (ℤ × O3) × Fin 4 → ℤ) : ((PL L).map f).sum = (L.map fun e => ∑ p, f (e, p)).sum := by
  unfold PL; induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map]
    congr 1

def nX (h : Fin 2) (k : ℕ) (L : OL) (κ : Bool) (X : ℕ) : List (ℤ × ℕ) := (PL L).map fun a =>
  (a.1.1 * cu (oi a.1.2) a.2.val k, g1 (np k) (b0 h) (aU (tb2 κ) (f0 a.1.2 a.2).val k) (g1 (np k) (b1 h) (aU (tb2 κ) (f1 a.1.2 a.2).val k) X))
def nY (h : Fin 2) (k : ℕ) (L : OL) (κ : Bool) (X : ℕ) : List (ℤ × ℕ) := (PL L).map fun a =>
  (a.1.1 * cd (oi a.1.2) a.2.val (k + 1), g1 (np k) (b0 h) (aD (tb2 κ) (f0 a.1.2 a.2).val k) (g1 (np k) (b1 h) (aD (tb2 κ) (f1 a.1.2 a.2).val k) X))
/-- The sign of a pair of odd parities. -/
def sP (h : Fin 2) (k i X : ℕ) : ℕ := lcX W (DD (np k)) (2 ^ B) [(1, X), (-2, g1 (np k) (b0 h) (dP k i) (g1 (np k) (b1 h) (dP k i) X))]
def cX (h : Fin 2) (k : ℕ) (L : OL) (κ : Bool) (A : ℕ) : ℕ := sP h k 1 (lcX W (DD (np k)) (2 ^ B) (nX h k L κ (pd4 (nn k) (np k) A)))
def cY (h : Fin 2) (k : ℕ) (L : OL) (κ : Bool) (A : ℕ) : ℕ := sP h k 0 (lcX W (DD (np k)) (2 ^ B) (nY h k L κ (pd4 (nn (k + 1)) (np k) A)))

/-- Support of an array. -/
def Sup (h : Fin 2) (k : ℕ) (s : Bool) (v : ℕ → ℤ) : Prop := ∀ j < DD (np k), qD h k j * v j = (bif s then 1 else -1) * v j

theorem sP_rep (h : Fin 2) {k i : ℕ} (hk : k < 6) (hi : i < 2) {X : ℕ} {v : ℕ → ℤ} (r : Rep W (DD (np k)) (2 ^ B) (2 ^ 51) v X) :
    Rep W (DD (np k)) (2 ^ B) (2 ^ 53) (fun j => (1 - 2 * (dr k i (dgt (np k) (b0 h) j) * dr k i (dgt (np k) (b1 h) j))) * v j) (sP h k i X) := by
  have o := (dia_ok k hk i hi).1
  have a := g1_rep hk (b0 h) o.2.2.1 o.2.2.2 (g1_rep hk (b1 h) o.2.2.1 o.2.2.2 r (by decide)) (by decide)
  refine rep_congr (lc_rep par (m := 2 ^ 51) (by decide) (m' := 2 ^ 53) (by decide) (.cons r (.cons a .nil)) (by change (1 + (2 + 0)) * 2 ^ 51 ≤ _; decide)) fun j _ => ?_
  unfold lcV lcV lcV; rw [lv_dP hk hi, lv_dP hk hi]; ring
theorem sg_dr {k i r r' : ℕ} (hr : r < nn (k + i)) (hr' : r' < nn (k + i)) : 1 - 2 * (dr k i r * dr k i r') = sg2 (ch (stt (k + i) r)) (ch (stt (k + i) r')) := by
  unfold dr sg2
  by_cases a : ch (stt (k + i) r) = 1 <;> by_cases b : ch (stt (k + i) r') = 1 <;> simp [a, b, hr, hr']

theorem dr_ne (k i r r' : ℕ) : 1 - 2 * (dr k i r * dr k i r') ≠ 0 := by unfold dr; split_ifs <;> decide

section
variable {h : Fin 2} {k : ℕ} (hk : k < 6)
include hk
/-- Level operators with a single table vanish at digits without entries. -/
theorem qD_ne {s : Bool} {v : ℕ → ℤ} (S : Sup h k s v) {j : ℕ} (hj : j < DD (np k)) (n : v j ≠ 0) : qD h k j = bif s then 1 else -1 :=
  mul_right_cancel₀ n (S j hj)
theorem qD_valid {j : ℕ} {s : Bool} (e : qD h k j = bif s then 1 else -1) (b : Fin 4) : dgt (np k) b j < nn (k + lb h b) := by
  by_contra c
  have z : dq k (lb h b) (dgt (np k) b j) = 0 := ite_eq_right c
  have : qD h k j = 0 := by unfold qD; fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at z <;> rw [z] <;> ring
  rw [this] at e; cases s <;> exact absurd e (by decide)
end

theorem XX_eq {h : Fin 2} {k : ℕ} (hk : k < 6) {L : OL} {κ : ℕ → Bool} {v : ℕ → ℤ} {A : ℕ} (r : Rep W (DD (nn k)) (2 ^ B) (2 ^ 46) v A)
    (hw : Nat.ble (Nat.mul (lcW (nX h k L (κ k) (pd4 (nn k) (np k) A))) (2 ^ 46)) (2 ^ 51) = true) :
    ∃ w, Rep W (DD (np k)) (2 ^ B) (2 ^ 53) w (cX h k L (κ k) A) ∧ (∀ j, dgt (np k) (b0 h) j < nn (k + 1) → dgt (np k) (b1 h) j < nn (k + 1) → w j = XX h k L κ v j) ∧ ∀ j, w j = 0 → XX h k L κ v j = 0 := by
  obtain ⟨n0, n1, n2⟩ := np_ok k hk
  have p := pd4_rep (nn_pos (by omega)) n1 (by decide) r
  have t (a : (ℤ × O3) × Fin 4) := g1_rep hk (b0 h) (tab_ok (κ k) (f0 a.1.2 a.2) k hk).1 (tab_ok (κ k) (f0 a.1.2 a.2) k hk).2.2.1
    (g1_rep hk (b1 h) (tab_ok (κ k) (f1 a.1.2 a.2) k hk).1 (tab_ok (κ k) (f1 a.1.2 a.2) k hk).2.2.1 p (by decide)) (by decide)
  have l := lc_rep par (m := 2 ^ 46) (by decide) (m' := 2 ^ 51) (by decide) (reps_map (fun a : (ℤ × O3) × Fin 4 => a.1.1 * cu (oi a.1.2) a.2.val k) _ _ (PL L) fun a _ => t a) (Nat.le_of_ble_eq_true hw)
  have e (j) : lcV ((PL L).map fun a => (a.1.1 * cu (oi a.1.2) a.2.val k, lv (aU (tb2 (κ k)) (f0 a.1.2 a.2).val k).M (np k) (sB (np k) (b0 h)) (lv (aU (tb2 (κ k)) (f1 a.1.2 a.2).val k).M (np k) (sB (np k) (b1 h)) (pdv (nn k) (np k) v)))) j = X0 h k L (κ k) (pdv (nn k) (np k) v) j := by
    rw [lcV_map, PL_sum]; rfl
  refine ⟨_, sP_rep h hk (by decide : 1 < 2) l, fun j h0 h1 => ?_, fun j z => ?_⟩
  · rw [sg_dr h0 h1, e]; rfl
  · rw [e] at z; unfold XX; rw [(mul_eq_zero.mp z).resolve_left (dr_ne _ _ _ _), mul_zero]
theorem YY_eq {h : Fin 2} {k : ℕ} (hk : k < 6) {L : OL} {κ : ℕ → Bool} {v : ℕ → ℤ} {A : ℕ} (r : Rep W (DD (nn (k + 1))) (2 ^ B) (2 ^ 46) v A)
    (hw : Nat.ble (Nat.mul (lcW (nY h k L (κ (k + 1)) (pd4 (nn (k + 1)) (np k) A))) (2 ^ 46)) (2 ^ 51) = true) :
    ∃ w, Rep W (DD (np k)) (2 ^ B) (2 ^ 53) w (cY h k L (κ (k + 1)) A) ∧ (∀ j, dgt (np k) (b0 h) j < nn k → dgt (np k) (b1 h) j < nn k → w j = YY h k L κ v j) ∧ ∀ j, w j = 0 → YY h k L κ v j = 0 := by
  obtain ⟨n0, n1, n2⟩ := np_ok k hk
  have p := pd4_rep (nn_pos (by omega)) n2 (by decide) r
  have t (a : (ℤ × O3) × Fin 4) := g1_rep hk (b0 h) (tab_ok (κ (k + 1)) (f0 a.1.2 a.2) k hk).2.1 (tab_ok (κ (k + 1)) (f0 a.1.2 a.2) k hk).2.2.2
    (g1_rep hk (b1 h) (tab_ok (κ (k + 1)) (f1 a.1.2 a.2) k hk).2.1 (tab_ok (κ (k + 1)) (f1 a.1.2 a.2) k hk).2.2.2 p (by decide)) (by decide)
  have l := lc_rep par (m := 2 ^ 46) (by decide) (m' := 2 ^ 51) (by decide) (reps_map (fun a : (ℤ × O3) × Fin 4 => a.1.1 * cd (oi a.1.2) a.2.val (k + 1)) _ _ (PL L) fun a _ => t a) (Nat.le_of_ble_eq_true hw)
  have e (j) : lcV ((PL L).map fun a => (a.1.1 * cd (oi a.1.2) a.2.val (k + 1), lv (aD (tb2 (κ (k + 1))) (f0 a.1.2 a.2).val k).M (np k) (sB (np k) (b0 h)) (lv (aD (tb2 (κ (k + 1))) (f1 a.1.2 a.2).val k).M (np k) (sB (np k) (b1 h)) (pdv (nn (k + 1)) (np k) v)))) j = Y0 h k L (κ (k + 1)) (pdv (nn (k + 1)) (np k) v) j := by
    rw [lcV_map, PL_sum]; rfl
  refine ⟨_, sP_rep h hk (by decide : 0 < 2) l, fun j h0 h1 => ?_, fun j z => ?_⟩
  · rw [sg_dr h0 h1, e]; rfl
  · rw [e] at z; unfold YY; rw [(mul_eq_zero.mp z).resolve_left (dr_ne _ _ _ _), mul_zero]

#print axioms pd4_rep
#print axioms spD_get
#print axioms XX_eq
end
end FCP.TwoCol
