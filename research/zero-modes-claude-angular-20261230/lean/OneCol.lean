import TwoDot
import OneTab

/-! LOCAL CANDIDATE, not qualified. Bilinears inside one block, on arrays.

For the 27 bilinears of `OneTab` the two operators of every term lie in the same block (`same_ok`), so the strings of the lower blocks cancel and the
exponent depends on the state of that block only. **`one_array`**: such a bilinear sends an array to `2 u m` times the packed level operator of its table.
**`o1_rep`**: evaluation of combinations with a common unit. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.OneCol
noncomputable section
open OAI.BFSSQuantum FCP.PackedColumns FCP.BlockForm FCP.DigitArrays FCP.PackOps FCP.TwoCol
open FCP.TriangleGauge (sp)
open FCP.BlockArrays (nn nn_pos stt ix uz ipZ cz cz_add cz_ip cz_uz cz_zero uc sB sB_pos dgt dgt_lt dgt_set DD lvs lvs_ok lvs_sum flip_sum Sk_nodup par W B St tg)
open FCP.LiteralGenerators (th)
open FCP.OneTab
open Finset

def ts (b : Fin 4) (h r : Fin 2) : Fin 16 := ⟨2 * (b.val + 4 * h.val) + r.val, by omega⟩
theorem ts_bij : Function.Bijective fun q : Fin 4 × Fin 2 × Fin 2 => ts q.1 q.2.1 q.2.2 := by decide +kernel
abbrev O4 := Fin 3 × Fin 3 × Fin 3 × Fin 3
/-- Second label of a term, its two modes. -/
def tt (o : O4) (b : Fin 4) (h r : Fin 2) : Fin 16 := tw (sp o.1) (sp o.2.2.1) (ts b h r)
def u1 (o : O4) (h : Fin 2) : Fin 6 := mo (ts 0 h 0) o.2.1
def u2 (o : O4) (h : Fin 2) : Fin 6 := mo (tt o 0 h 0) o.2.2.2
theorem same_ok : ∀ (o : O4) (b : Fin 4) (h r : Fin 2), bq (ts b h r) o.2.1 = b ∧ mo (ts b h r) o.2.1 = u1 o h ∧ bq (tt o b h r) o.2.2.2 = b ∧ mo (tt o b h r) o.2.2.2 = u2 o h := by decide +kernel

/-- Exponent and image inside the block. -/
def e1 (o : O4) (b : Fin 4) (h r : Fin 2) (t : B2) : ZMod 4 :=
  sx (sp o.1) (sp o.2.2.1) (ts b h r) + (Uf (u2 o h) t + dbl (oc (u2 o h) t * ((tt o b h r).val % 2 : ℕ)) + ((tt o b h r).val % 2 : ℕ)) +
    (Uf (u1 o h) (fm (u2 o h) t) + dbl (oc (u1 o h) (fm (u2 o h) t) * ((ts b h r).val % 2 : ℕ)) + ((ts b h r).val % 2 : ℕ))
def im (o : O4) (h : Fin 2) (t : B2) : B2 := fm (u1 o h) (fm (u2 o h) t)

theorem one_exp (o : O4) (b : Fin 4) (h r : Fin 2) (τ : Fin 4 → B2) :
    sx (sp o.1) (sp o.2.2.1) (ts b h r) + (eo (tt o b h r) o.2.2.2 τ + eo (ts b h r) o.2.1 (ft (tt o b h r) o.2.2.2 τ)) = e1 o b h r (τ b) ∧
      ft (ts b h r) o.2.1 (ft (tt o b h r) o.2.2.2 τ) = Function.update τ b (im o h (τ b)) := by
  obtain ⟨a1, a2, a3, a4⟩ := same_ok o b h r
  constructor
  · unfold eo ft e1; rw [a1, a2, a3, a4, Function.update_self]
    have s : ∑ b', (if b' < b then pt (Function.update τ b (fm (u2 o h) (τ b)) b') else 0) = ∑ b', if b' < b then pt (τ b') else 0 :=
      sum_congr rfl fun b' _ => by
        by_cases l : b' < b
        · rw [ite_eq_left l, ite_eq_left l, Function.update_of_ne (ne_of_lt l)]
        · rw [ite_eq_right l, ite_eq_right l]
    have d : ∀ x : ZMod 2, dbl x + dbl x = 0 := by decide
    rw [s]; linear_combination d (∑ b', if b' < b then pt (τ b') else 0)
  · unfold ft im; rw [a1, a2, a3, a4, Function.update_self, Function.update_idem]

theorem one_terms (o : O4) (τ : Fin 4 → B2) :
    QQ th (sp o.1, o.2.1) (sp o.2.2.1, o.2.2.2) (Eb τ) = ∑ b, ∑ h, (∑ r, ip (e1 o b h r (τ b))) • Eb (Function.update τ b (im o h (τ b))) := by
  rw [QQ_sum, ← ts_bij.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_smul]
  refine sum_congr rfl fun r _ => ?_
  obtain ⟨a, c⟩ := one_exp o b h r τ
  dsimp only
  rw [pair_Eb, smul_smul, ← ip_add]; dsimp only
  unfold tt at a c
  rw [a, c]

/-! ### Tables -/
def zz (o : O4) (b : Fin 4) (h : Fin 2) (t : B2) : ℤ × ℤ := ipZ (e1 o b h 0 t) + ipZ (e1 o b h 1 t)
def clB (o k q : ℕ) : Bool := (List.finRange 2).all fun h => ((List.finRange 4).all fun b => decide (zz (qd o) b h (stt k q) = zz (qd o) 0 h (stt k q))) &&
  (decide (zz (qd o) 0 h (stt k q) = (0, 0)) || (Nat.ble (Nat.succ (ix k (im (qd o) h (stt k q)))) (nn k) && decide (stt k (ix k (im (qd o) h (stt k q))) = im (qd o) h (stt k q))))
theorem clB_ok : ∀ o < 27, ∀ k < 7, ∀ q < nn k, clB o k q = true := by decide +kernel
theorem co_ok : ∀ o < 27, ∀ k < 7, ∀ q < nn k, ∀ r < nn k,
    (bif Nat.beq (ix k (im (qd o) 0 (stt k q))) r then zz (qd o) 0 0 (stt k q) else (0, 0)) + (bif Nat.beq (ix k (im (qd o) 1 (stt k q))) r then zz (qd o) 0 1 (stt k q) else (0, 0)) =
      uz (qu o k) (qm o * ent (tQ o k).M r q) := by decide +kernel
theorem tQ_ok : ∀ o < 27, ∀ k < 7, okT (nn k) (tQ o k) = true := by decide +kernel

section Gen
variable {A : Type*} [AddCommGroup A] [Module ℂ A] (E : (Fin 4 → B2) → A)
theorem one_block {o : ℕ} (ho : o < 27) {k : ℕ} (hk : k < 7) {q : ℕ} (hq : q < nn k) (b : Fin 4) (g : B2 → A) :
    ∑ h, (∑ r, ip (e1 (qd o) b h r (stt k q))) • g (im (qd o) h (stt k q)) = ∑ r ∈ range (nn k), (2 * uc (qu o k) * ((qm o * ent (tQ o k).M r q : ℤ) : ℂ)) • g (stt k r) := by
  have c := clB_ok o ho k hk q hq
  unfold clB at c
  have c (h : Fin 2) := List.all_eq_true.mp c h (List.mem_finRange h)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
  have s (h : Fin 2) : (∑ r, ip (e1 (qd o) b h r (stt k q))) = cz (zz (qd o) 0 h (stt k q)) := by
    rw [← of_decide_eq_true (List.all_eq_true.mp (c h).1 b (List.mem_finRange b)), Fin.sum_univ_two, ← cz_ip, ← cz_ip, ← cz_add]; rfl
  have f (h : Fin 2) := flip_sum (fun r => g (stt k r)) (g (im (qd o) h (stt k q))) (N := nn k) (i := ix k (im (qd o) h (stt k q))) (c := zz (qd o) 0 h (stt k q))
    ((c h).2.imp id fun e => ⟨Nat.le_of_ble_eq_true e.1, by rw [e.2]⟩)
  rw [Fin.sum_univ_two, s, s, ← f 0, ← f 1, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [← add_smul, ← cz_add, co_ok o ho k hk q hq r (mem_range.mp hr), cz_uz]

/-- The column property. -/
def Col1 (Q : A →ₗ[ℂ] A) (o : O4) : Prop := ∀ τ, Q (E τ) = ∑ b, ∑ h, (∑ r, ip (e1 o b h r (τ b))) • E (Function.update τ b (im o h (τ b)))
/-- **A bilinear inside the blocks, on an array.** -/
theorem one_lvl {Q : A →ₗ[ℂ] A} {o : ℕ} (ho : o < 27) (hQ : Col1 E Q (qd o)) {k : ℕ} (hk : k < 7) (v : ℕ → ℤ) :
    Q (lvl E k v) = (2 * uc (qu o k) * (qm o : ℂ)) • lvl E k (sumV (nn k) (lvs (nn k) (tQ o k).M) v) := by
  have hN := nn_pos hk
  obtain ⟨-, l, m⟩ := okT_get (tQ_ok o ho k hk)
  have key := sumV_sum hN (fun j => E fun b => stt k (dgt (nn k) b j)) v _ (lvs_ok hN l m)
  unfold lvl
  change Q (∑ j ∈ range (DD (nn k)), (v j : ℂ) • E fun b => stt k (dgt (nn k) b j)) = (2 * uc (qu o k) * (qm o : ℂ)) • ex (fun j => E fun b => stt k (dgt (nn k) b j)) (DD (nn k)) _
  rw [← key, map_sum, smul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [map_smul, smul_comm]
  refine congrArg _ ?_
  rw [hQ, ← lvs_sum (fun j => E fun b => stt k (dgt (nn k) b j)) (nn k) j (tQ o k).M]
  refine sum_congr rfl fun b _ => ?_
  rw [one_block ho hk (dgt_lt hN b j) b fun t => E (Function.update (fun b => stt k (dgt (nn k) b j)) b t)]
  refine sum_congr rfl fun r hr => ?_
  have e : Function.update (fun b => stt k (dgt (nn k) b j)) b (stt k r) = fun b' => stt k (dgt (nn k) b' (j - dgt (nn k) b j * sB (nn k) b + r * sB (nn k) b)) := by
    funext b'; rw [dgt_set hN hj (mem_range.mp hr)]
    by_cases c : b' = b
    · subst c; rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne c, ite_eq_right c]
  rw [e]; congr 1; push_cast; ring
end Gen

/-! ### Evaluation -/
abbrev QL := List (ℤ × ℕ)
/-- Four strides with their periods. -/
def st4 (N : ℕ) : List (ℕ × ℕ) := [(sB N 0, 1), (sB N 1, N), (sB N 2, N * N), (sB N 3, N * N * N)]
theorem st4_ok : ∀ k < 7, okS2 (DD (nn k)) (nn k) (st4 (nn k)) := by
  intro k hk e he
  have hN := nn_pos hk
  have b : ∀ k < 7, nn k * nn k * nn k < 2 ^ 20 ∧ nn k * nn k < 2 ^ 20 ∧ nn k < 2 ^ 20 := by decide
  obtain ⟨b1, b2, b3⟩ := b k hk
  unfold st4 at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨sB_pos hN 0, by change 1 * nn k * nn k * nn k * nn k = 1 * nn k * nn k * nn k * nn k * 1; ring, by norm_num⟩
  · exact ⟨sB_pos hN 1, by change 1 * nn k * nn k * nn k * nn k = 1 * nn k * nn k * nn k * nn k; ring, b3⟩
  · exact ⟨sB_pos hN 2, by change 1 * nn k * nn k * nn k * nn k = 1 * nn k * nn k * (nn k * nn k); ring, b2⟩
  · exact ⟨sB_pos hN 3, by change 1 * nn k * nn k * nn k * nn k = 1 * nn k * (nn k * nn k * nn k); ring, b1⟩
def tl (L : QL) (k : ℕ) : TL := L.map fun e => (e.1 * qm e.2, tQ e.2 k)
/-- The array of a combination. -/
def oV (L : QL) (k : ℕ) (v : ℕ → ℤ) : ℕ → ℤ := gop (nn k) (st4 (nn k)) (tl L k) v
def oN (L : QL) (k X : ℕ) : ℕ := gap (nn k) (st4 (nn k)) (zr (DD (nn k))) (tl L k) X
/-- Numbers in range and weight. -/
def okL (L : QL) (k e : ℕ) : Bool := (L.all fun a => Nat.ble (Nat.succ a.2) 27) && Nat.ble (Nat.mul (Nat.mul (gW (tl L k)) 4) (Nat.pow 2 e)) (Nat.pow 2 B)
def o1B (L : QL) (e k X R : ℕ) : Bool := okL L k e && (tg k 49 (oN L k X) && Nat.beq (oN L k X) R)
theorem o1_rep {L : QL} {e k X R : ℕ} {v : ℕ → ℤ} (hk : k < 7) (he : Nat.ble e B = true) (h : St k e v X) (c : o1B L e k X R = true) : St k 49 (oV L k v) R := by
  unfold o1B okL at c; simp only [Bool.and_eq_true] at c
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := c
  have t : ∀ a ∈ tl L k, okT (nn k) a.2 = true := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact tQ_ok b.2 (Nat.le_of_ble_eq_true (List.all_eq_true.mp c1 b hb)) k hk
  have r := gap_rep (nn_pos hk) (st4_ok k hk) h (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_ble_eq_true he)) _ t (Nat.le_of_ble_eq_true c2) le_rfl
  have r := tight_rep par r le_rfl (by decide : 49 < B) (by decide) c3
  exact Nat.eq_of_beq_eq_true c4 ▸ r

/-- Units agree along a list. -/
def okU (L : QL) (u : ℕ → Bool) : Prop := ∀ e ∈ L, e.2 < 27 ∧ ∀ k < 7, qu e.2 k = u k
theorem oV_eq {L : QL} {u : ℕ → Bool} (h : okU L u) {k : ℕ} (hk : k < 7) (v : ℕ → ℤ) (j : ℕ) :
    oV L k v j = (L.map fun e => e.1 * (qm e.2 * sumV (nn k) (lvs (nn k) (tQ e.2 k).M) v j)).sum := by
  unfold oV gop tl; rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e _ => by dsimp only [Function.comp_apply]; rw [mul_assoc]; rfl)
section Gen2
variable {A : Type*} [AddCommGroup A] [Module ℂ A] (E : (Fin 4 → B2) → A) (Q : ℕ → A →ₗ[ℂ] A)
/-- A combination applied to a vector. -/
def QA (L : QL) (w : A) : A := (L.map fun e => (e.1 : ℂ) • Q e.2 w).sum
theorem lvl_list {α : Type*} (k : ℕ) (L : List α) (f : α → ℕ → ℤ) : lvl E k (fun j => (L.map fun e => f e j).sum) = (L.map fun e => lvl E k (f e)).sum := by
  unfold lvl; rw [list_fsum]
  refine sum_congr rfl fun j _ => ?_
  induction L with
  | nil => simp
  | cons e L ih => dsimp only at ih ⊢; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih, ← add_smul]; push_cast; rfl
theorem lvl_smul (k : ℕ) (c : ℤ) (v : ℕ → ℤ) : lvl E k (fun j => c * v j) = (c : ℂ) • lvl E k v := by
  unfold lvl; rw [smul_sum]; exact sum_congr rfl fun j _ => by rw [smul_smul]; push_cast; rfl
/-- **Combinations on one level.** -/
theorem QA_lvl {L : QL} {u : ℕ → Bool} (hL : okU L u) (hQ : ∀ o < 27, Col1 E (Q o) (qd o)) {k : ℕ} (hk : k < 7) (v : ℕ → ℤ) : QA Q L (lvl E k v) = (2 * uc (u k)) • lvl E k (oV L k v) := by
  have e : oV L k v = fun j => (L.map fun e => e.1 * (qm e.2 * sumV (nn k) (lvs (nn k) (tQ e.2 k).M) v j)).sum := funext (oV_eq hL hk v)
  rw [e, lvl_list E k L fun e j => e.1 * (qm e.2 * sumV (nn k) (lvs (nn k) (tQ e.2 k).M) v j), list_smul]
  unfold QA
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  obtain ⟨h1, h2⟩ := hL a ha
  rw [one_lvl E h1 (hQ _ h1) hk, h2 k hk, lvl_smul E k a.1, lvl_smul E k (qm a.2), smul_smul, smul_smul, smul_smul]; congr 1; ring
end Gen2

#print axioms one_terms
#print axioms one_lvl
#print axioms QA_lvl
#print axioms o1_rep
end
end FCP.OneCol
