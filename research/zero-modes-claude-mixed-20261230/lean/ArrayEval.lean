import PhiSource

/-! LOCAL CANDIDATE, not qualified. Evaluation of the field and of `Φ` on stored arrays.

`ap L k X` is one application of a combination of contractions to the stored array `X`. `ap_rep`: it stores
`opT L k v`, with values up to `2^e` certified by one mask (`tight`). `phN` stores `phiV`. -/

set_option maxRecDepth 8000
set_option linter.unusedVariables false

namespace FCP.BlockArrays
open FCP.DigitArrays
open Finset

/-! ### The matrices as groups of equal offset -/
def GP : ℕ → ℕ → ℕ → List Grp
  | 0, 0, 0 => []
  | 0, 0, 1 => [(1, false, [2, 5]), (1, true, [1, 4])]
  | 0, 0, 2 => [(1, false, [5, 8, 11]), (1, true, [4, 7, 10]), (3, false, [9, 10, 11]), (3, true, [6, 7, 8])]
  | 0, 0, 3 => [(1, false, [12, 15, 18]), (1, true, [11, 14, 17]), (3, false, [7, 8, 9]), (3, true, [4, 5, 6])]
  | 0, 0, 4 => [(1, false, [2, 14]), (1, true, [1, 13])]
  | 0, 0, 5 => []
  | 0, 0, 6 => []
  | 0, 1, 0 => []
  | 0, 1, 1 => [(4, false, [5]), (4, true, [1])]
  | 0, 1, 2 => [(1, true, [11]), (5, false, [6]), (5, true, [7]), (7, false, [9]), (7, true, [0]), (9, false, [13, 14]), (11, true, [0])]
  | 0, 1, 3 => [(2, false, [19]), (2, true, [17]), (4, false, [10, 11]), (4, true, [6, 7]), (8, false, [8]), (8, true, [0]), (14, false, [15, 16]), (14, true, [1, 2])]
  | 0, 1, 4 => [(1, false, [12]), (3, true, [1, 2]), (5, false, [12]), (5, true, [9]), (7, false, [7]), (7, true, [6]), (11, false, [11])]
  | 0, 1, 5 => [(2, false, [4]), (2, true, [2])]
  | 0, 1, 6 => []
  | 0, 2, 0 => []
  | 0, 2, 1 => [(2, false, [4]), (4, true, [1])]
  | 0, 2, 2 => [(5, false, [6]), (5, true, [1]), (7, false, [9]), (7, true, [2]), (9, false, [13, 14]), (9, true, [4, 5])]
  | 0, 2, 3 => [(2, false, [10]), (2, true, [17]), (4, false, [19]), (4, true, [6, 7]), (6, false, [6]), (8, false, [12]), (8, true, [0]), (10, false, [13]), (14, true, [1, 2]), (16, false, [17])]
  | 0, 2, 4 => [(1, false, [12]), (1, true, [11]), (5, false, [12]), (5, true, [7]), (7, false, [7]), (7, true, [0]), (11, false, [11]), (11, true, [0])]
  | 0, 2, 5 => [(2, true, [2]), (4, false, [5])]
  | 0, 2, 6 => []
  | 1, 0, 0 => []
  | 1, 0, 1 => [(1, false, [3]), (1, true, [2])]
  | 1, 0, 2 => [(2, true, [1, 11]), (4, false, [4]), (6, false, [12, 14]), (8, false, [10]), (10, true, [1, 3])]
  | 1, 0, 3 => [(3, false, [3]), (3, true, [0]), (5, false, [11]), (5, true, [6]), (7, false, [14, 19]), (7, true, [7, 12]), (11, false, [16]), (11, true, [5]), (13, false, [15]), (13, true, [2])]
  | 1, 0, 4 => [(2, false, [3, 13]), (4, true, [10]), (6, true, [0, 2]), (8, true, [4]), (10, false, [11, 13])]
  | 1, 0, 5 => [(5, false, [5]), (5, true, [0])]
  | 1, 0, 6 => []
  | 1, 1, 0 => []
  | 1, 1, 1 => [(2, false, [2, 5]), (2, true, [0, 3])]
  | 1, 1, 2 => [(2, false, [5, 8, 11]), (2, true, [3, 6, 9]), (6, false, [9, 10, 11]), (6, true, [3, 4, 5])]
  | 1, 1, 3 => [(2, false, [12, 15, 18]), (2, true, [10, 13, 16]), (6, false, [7, 8, 9]), (6, true, [1, 2, 3])]
  | 1, 1, 4 => [(2, false, [2, 14]), (2, true, [0, 12])]
  | 1, 1, 5 => []
  | 1, 1, 6 => []
  | 1, 2, 0 => []
  | 1, 2, 1 => [(2, false, [2]), (2, true, [3])]
  | 1, 2, 2 => [(2, false, [2, 5, 8, 11]), (2, true, [12]), (6, true, [3, 4, 5])]
  | 1, 2, 3 => [(2, false, [3, 6, 9, 12, 15, 18]), (6, true, [1, 2, 3, 10, 11, 12])]
  | 1, 2, 4 => [(2, false, [5, 8, 11, 14]), (2, true, [0]), (6, true, [3, 4, 5])]
  | 1, 2, 5 => [(2, false, [5]), (2, true, [0])]
  | 1, 2, 6 => []
  | 2, 0, 0 => []
  | 2, 0, 1 => [(2, false, [3]), (4, true, [0])]
  | 2, 0, 2 => [(3, false, [12, 13]), (3, true, [9, 10]), (5, false, [5]), (5, true, [0]), (7, false, [8]), (7, true, [1])]
  | 2, 0, 3 => [(2, false, [2]), (2, true, [9]), (4, false, [12, 13]), (4, true, [0]), (6, true, [13]), (8, false, [19]), (8, true, [7]), (10, true, [6]), (14, false, [17, 18]), (16, true, [2])]
  | 2, 0, 4 => [(1, false, [3]), (1, true, [2]), (5, false, [7]), (5, true, [2]), (7, false, [14]), (7, true, [7]), (11, false, [14]), (11, true, [3])]
  | 2, 0, 5 => [(2, true, [1]), (4, false, [4])]
  | 2, 0, 6 => []
  | 2, 1, 0 => []
  | 2, 1, 1 => [(1, false, [4]), (1, true, [0])]
  | 2, 1, 2 => [(1, false, [13]), (1, true, [0, 3, 6, 9]), (3, false, [6, 7, 8])]
  | 2, 1, 3 => [(1, true, [1, 4, 7, 10, 13, 16]), (3, false, [4, 5, 6, 13, 14, 15])]
  | 2, 1, 4 => [(1, false, [1]), (1, true, [3, 6, 9, 12]), (3, false, [6, 7, 8])]
  | 2, 1, 5 => [(1, false, [1]), (1, true, [3])]
  | 2, 1, 6 => []
  | 2, 2, 0 => []
  | 2, 2, 1 => [(1, false, [1, 4]), (1, true, [0, 3])]
  | 2, 2, 2 => [(1, false, [4, 7, 10]), (1, true, [3, 6, 9]), (3, false, [6, 7, 8]), (3, true, [3, 4, 5])]
  | 2, 2, 3 => [(1, false, [11, 14, 17]), (1, true, [10, 13, 16]), (3, false, [4, 5, 6]), (3, true, [1, 2, 3])]
  | 2, 2, 4 => [(1, false, [1, 13]), (1, true, [0, 12])]
  | 2, 2, 5 => []
  | 2, 2, 6 => []
  | _, _, _ => []
def GQ : ℕ → ℕ → ℕ → List Grp
  | 0, 0, 0 => []
  | 0, 0, 1 => []
  | 0, 0, 2 => [(1, false, [2, 14]), (1, true, [1, 13])]
  | 0, 0, 3 => [(1, false, [3, 6, 9]), (1, true, [2, 5, 8]), (3, false, [16, 17, 18]), (3, true, [13, 14, 15])]
  | 0, 0, 4 => [(1, false, [5, 8, 11]), (1, true, [4, 7, 10]), (3, false, [9, 10, 11]), (3, true, [6, 7, 8])]
  | 0, 0, 5 => [(1, false, [2, 5]), (1, true, [1, 4])]
  | 0, 0, 6 => []
  | 0, 1, 0 => []
  | 0, 1, 1 => [(2, false, [4]), (2, true, [2])]
  | 0, 1, 2 => [(1, false, [12]), (5, false, [12]), (5, true, [1]), (7, false, [7]), (7, true, [2]), (9, true, [4, 5]), (11, false, [11])]
  | 0, 1, 3 => [(2, false, [10]), (2, true, [8]), (4, false, [19]), (4, true, [15]), (6, false, [6]), (6, true, [0]), (8, false, [12]), (8, true, [4]), (10, false, [13]), (10, true, [3]), (16, false, [17]), (16, true, [1])]
  | 0, 1, 4 => [(1, true, [11]), (3, false, [4, 5]), (5, false, [14]), (5, true, [7]), (7, false, [13]), (7, true, [0]), (11, true, [0])]
  | 0, 1, 5 => [(4, false, [5]), (4, true, [1])]
  | 0, 1, 6 => []
  | 0, 2, 0 => []
  | 0, 2, 1 => [(2, true, [2]), (4, false, [5])]
  | 0, 2, 2 => [(1, false, [12]), (1, true, [11]), (5, false, [12]), (5, true, [7]), (7, false, [7]), (7, true, [0]), (11, false, [11]), (11, true, [0])]
  | 0, 2, 3 => [(2, false, [19]), (2, true, [8]), (4, false, [10, 11]), (4, true, [15]), (6, true, [0]), (8, false, [8]), (8, true, [4]), (10, true, [3]), (14, false, [15, 16]), (16, true, [1])]
  | 0, 2, 4 => [(3, false, [4, 5]), (3, true, [1, 2]), (5, false, [14]), (5, true, [9]), (7, false, [13]), (7, true, [6])]
  | 0, 2, 5 => [(2, false, [4]), (4, true, [1])]
  | 0, 2, 6 => []
  | 1, 0, 0 => []
  | 1, 0, 1 => [(5, false, [5]), (5, true, [0])]
  | 1, 0, 2 => [(2, false, [3, 13]), (4, true, [0]), (6, true, [6, 8]), (8, true, [2]), (10, false, [11, 13])]
  | 1, 0, 3 => [(3, false, [19]), (3, true, [16]), (5, false, [13]), (5, true, [8]), (7, false, [7, 12]), (7, true, [0, 5]), (11, false, [14]), (11, true, [3]), (13, false, [17]), (13, true, [4])]
  | 1, 0, 4 => [(2, true, [1, 11]), (4, false, [14]), (6, false, [6, 8]), (8, false, [12]), (10, true, [1, 3])]
  | 1, 0, 5 => [(1, false, [3]), (1, true, [2])]
  | 1, 0, 6 => []
  | 1, 1, 0 => []
  | 1, 1, 1 => []
  | 1, 1, 2 => [(2, false, [2, 14]), (2, true, [0, 12])]
  | 1, 1, 3 => [(2, false, [3, 6, 9]), (2, true, [1, 4, 7]), (6, false, [16, 17, 18]), (6, true, [10, 11, 12])]
  | 1, 1, 4 => [(2, false, [5, 8, 11]), (2, true, [3, 6, 9]), (6, false, [9, 10, 11]), (6, true, [3, 4, 5])]
  | 1, 1, 5 => [(2, false, [2, 5]), (2, true, [0, 3])]
  | 1, 1, 6 => []
  | 1, 2, 0 => []
  | 1, 2, 1 => [(2, false, [5]), (2, true, [0])]
  | 1, 2, 2 => [(2, false, [14]), (2, true, [0, 3, 6, 9]), (6, false, [9, 10, 11])]
  | 1, 2, 3 => [(2, true, [1, 4, 7, 10, 13, 16]), (6, false, [7, 8, 9, 16, 17, 18])]
  | 1, 2, 4 => [(2, false, [2]), (2, true, [3, 6, 9, 12]), (6, false, [9, 10, 11])]
  | 1, 2, 5 => [(2, false, [2]), (2, true, [3])]
  | 1, 2, 6 => []
  | 2, 0, 0 => []
  | 2, 0, 1 => [(2, true, [1]), (4, false, [4])]
  | 2, 0, 2 => [(1, false, [3]), (1, true, [2]), (5, false, [7]), (5, true, [2]), (7, false, [14]), (7, true, [7]), (11, false, [14]), (11, true, [3])]
  | 2, 0, 3 => [(2, false, [11]), (2, true, [0]), (4, false, [4]), (4, true, [8, 9]), (6, false, [19]), (8, false, [15]), (8, true, [11]), (10, false, [16]), (14, true, [3, 4]), (16, false, [18])]
  | 2, 0, 4 => [(5, false, [13]), (5, true, [8]), (7, false, [12]), (7, true, [5]), (9, false, [9, 10]), (9, true, [0, 1])]
  | 2, 0, 5 => [(2, false, [3]), (4, true, [0])]
  | 2, 0, 6 => []
  | 2, 1, 0 => []
  | 2, 1, 1 => [(1, false, [1]), (1, true, [3])]
  | 2, 1, 2 => [(1, false, [1, 4, 7, 10]), (1, true, [12]), (3, true, [3, 4, 5])]
  | 2, 1, 3 => [(1, false, [2, 5, 8, 11, 14, 17]), (3, true, [1, 2, 3, 10, 11, 12])]
  | 2, 1, 4 => [(1, false, [4, 7, 10, 13]), (1, true, [0]), (3, true, [3, 4, 5])]
  | 2, 1, 5 => [(1, false, [4]), (1, true, [0])]
  | 2, 1, 6 => []
  | 2, 2, 0 => []
  | 2, 2, 1 => []
  | 2, 2, 2 => [(1, false, [1, 13]), (1, true, [0, 12])]
  | 2, 2, 3 => [(1, false, [2, 5, 8]), (1, true, [1, 4, 7]), (3, false, [13, 14, 15]), (3, true, [10, 11, 12])]
  | 2, 2, 4 => [(1, false, [4, 7, 10]), (1, true, [3, 6, 9]), (3, false, [6, 7, 8]), (3, true, [3, 4, 5])]
  | 2, 2, 5 => [(1, false, [1, 4]), (1, true, [0, 3])]
  | 2, 2, 6 => []
  | _, _, _ => []
/-- Strides. -/
def strd (N : ℕ) : List ℕ := [sB N 0, sB N 1, sB N 2, sB N 3]
theorem groups_ok : ∀ (a x : Fin 3), ∀ k < 7, okM (nn k) (R a.val x.val k) (GP a.val x.val k) (GQ a.val x.val k) = true ∧ okR (R a.val x.val k) = true := by decide +kernel

/-- Stored array with values up to `2^e`. -/
def St (k e : ℕ) (v : ℕ → ℤ) (X : ℕ) : Prop := Rep W (DD (nn k)) (2 ^ B) (2 ^ e) v X
/-- Positive and negative part of one contraction. -/
def kP (a x : Fin 3) (k X : ℕ) : ℕ := posN W (DD (nn k)) (nn k) (2 ^ B) X (GP a.val x.val k) (strd (nn k))
def kQ (a x : Fin 3) (k X : ℕ) : ℕ := negN W (DD (nn k)) (nn k) (2 ^ B) X (R a.val x.val k) (GQ a.val x.val k) (strd (nn k))
def upN (k X : ℕ) : List (ℤ × Fin 3 × Fin 3) → ℕ
  | [] => 0
  | (.ofNat 0, _, _) :: L => upN k X L
  | (.ofNat (n + 1), a, x) :: L => Nat.add (mul1 (n + 1) (kP a x k X)) (upN k X L)
  | (.negSucc n, a, x) :: L => Nat.add (mul1 (n + 1) (kQ a x k X)) (upN k X L)
def dnN (k X : ℕ) : List (ℤ × Fin 3 × Fin 3) → ℕ
  | [] => 0
  | (.ofNat 0, _, _) :: L => dnN k X L
  | (.ofNat (n + 1), a, x) :: L => Nat.add (mul1 (n + 1) (kQ a x k X)) (dnN k X L)
  | (.negSucc n, a, x) :: L => Nat.add (mul1 (n + 1) (kP a x k X)) (dnN k X L)
/-- One application of a combination. -/
def ap (L : List (ℤ × Fin 3 × Fin 3)) (k X : ℕ) : ℕ := Nat.sub (Nat.add (Nat.mul (2 ^ B) (rp W (DD (nn k)))) (upN k X L)) (dnN k X L)
/-- The certified bound. -/
def tg (k e X : ℕ) : Bool := tight W (DD (nn k)) B e X
def wL (L : List (ℤ × Fin 3 × Fin 3)) (k e : ℕ) : Bool := Nat.ble (Nat.mul (wtL (lvs (nn k) (cmM k L))) (Nat.pow 2 e)) (Nat.pow 2 B)

theorem cm_shape {k : ℕ} (hk : k < 7) (L : List (ℤ × Fin 3 × Fin 3)) : (cmM k L).length = nn k ∧ ∀ row ∈ cmM k L, ∀ q ∈ row, q.1 < nn k := by
  refine ⟨by unfold cmM; rw [List.length_map, List.length_range], fun row hr q hq => ?_⟩
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
  obtain ⟨l, hl, hq⟩ := List.mem_flatten.mp hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
  have : ∀ c : ℤ, q ∈ scR c ((R e.2.1.val e.2.2.val k).getD r []) → q.1 < nn k := fun c h => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    obtain ⟨l, h⟩ := R_shape e.2.1 e.2.2 k hk
    have hr := List.mem_range.mp hr'
    rw [List.getD_eq_getElem _ _ (by rw [l]; exact hr)] at hp
    exact h _ (List.getElem_mem _) p hp
  split at hq
  · exact absurd hq List.not_mem_nil
  · exact this _ hq

theorem strd_ok {N : ℕ} (hN : 0 < N) : okS' (DD N) N (strd N) := by
  intro s hs
  have h := lvs_ok hN (M := (List.range N).map fun _ => []) (by rw [List.length_map, List.length_range]) (fun row hr q hq => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact absurd hq List.not_mem_nil)
  unfold strd at hs
  have : (s, (List.range N).map fun _ => ([] : List (ℕ × ℤ))) ∈ lvs N ((List.range N).map fun _ => []) := by
    unfold lvs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  exact ⟨(h _ this).1, (h _ this).2.1⟩

theorem k_pair (a x : Fin 3) {k e X : ℕ} {v : ℕ → ℤ} (hk : k < 7) (h : St k e v X) (he : e ≤ B) :
    (kP a x k X : ℤ) - kQ a x k X = ∑ j ∈ range (DD (nn k)), sumV (nn k) (lvs (nn k) (R a.val x.val k)) v j * 2 ^ (W * j) := by
  obtain ⟨l, m⟩ := R_shape a x k hk
  obtain ⟨g, r⟩ := groups_ok a x k hk
  exact pair_eq par (nn_pos hk) h (Nat.pow_le_pow_right (by norm_num) he) g m l r (strd (nn k)) (strd_ok (nn_pos hk))

theorem updn {k e X : ℕ} {v : ℕ → ℤ} (hk : k < 7) (h : St k e v X) (he : e ≤ B) : ∀ L : List (ℤ × Fin 3 × Fin 3),
    (upN k X L : ℤ) - dnN k X L = ∑ j ∈ range (DD (nn k)), opT L k v j * 2 ^ (W * j)
  | [] => by
    change ((0 : ℕ) : ℤ) - (0 : ℕ) = _
    rw [sum_eq_zero fun j _ => by rw [opT_eq hk, List.map_nil, List.sum_nil, zero_mul]]; rfl
  | (c, a, x) :: L => by
    have ih := updn hk h he L
    have p := k_pair a x hk h he
    have s : ∑ j ∈ range (DD (nn k)), opT ((c, a, x) :: L) k v j * 2 ^ (W * j) = c * ((kP a x k X : ℤ) - kQ a x k X) + ((upN k X L : ℤ) - dnN k X L) := by
      rw [ih, p, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [opT_eq hk, opT_eq hk, List.map_cons, List.sum_cons]; ring
    rw [s]
    match c with
    | .ofNat 0 => change (upN k X L : ℤ) - dnN k X L = (0 : ℤ) * _ + _; ring
    | .ofNat (n + 1) =>
      change ((mul1 (n + 1) (kP a x k X) + upN k X L : ℕ) : ℤ) - (mul1 (n + 1) (kQ a x k X) + dnN k X L : ℕ) = ((n + 1 : ℕ) : ℤ) * _ + _
      rw [mul1_eq, mul1_eq]; push_cast; ring
    | .negSucc n =>
      change ((mul1 (n + 1) (kQ a x k X) + upN k X L : ℕ) : ℤ) - (mul1 (n + 1) (kP a x k X) + dnN k X L : ℕ) = Int.negSucc n * _ + _
      rw [mul1_eq, mul1_eq, Int.negSucc_eq]; push_cast; ring

theorem ap_rep {L : List (ℤ × Fin 3 × Fin 3)} {k e e' X : ℕ} {v : ℕ → ℤ} (hk : k < 7) (h : St k e v X) (he : e ≤ B) (hw : wL L k e = true) (he' : e' < B) (ht : tg k e' (ap L k X) = true) :
    St k e' (opT L k v) (ap L k X) := by
  have hN := nn_pos hk
  have hb : 2 ^ e ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) he
  obtain ⟨l, m⟩ := cm_shape hk L
  have bd := (op_rep par hN h hb (lvs_ok hN l m) (Nat.le_of_ble_eq_true hw) le_rfl).bd
  have bd : ∀ j < DD (nn k), |opT L k v j| ≤ (2 ^ B : ℕ) := bd
  refine tight_rep par (m := 2 ^ B) ⟨bd, ?_⟩ le_rfl he' (by decide) ht
  have u := updn hk h he L
  have r : ((rp W (DD (nn k)) : ℕ) : ℤ) = ∑ j ∈ range (DD (nn k)), 2 ^ (W * j) := by rw [rp_eq par.pos]; push_cast; rfl
  have t : (2 ^ B : ℕ) * (rp W (DD (nn k)) : ℤ) + upN k X L - dnN k X L = ∑ j ∈ range (DD (nn k)), (opT L k v j + (2 ^ B : ℕ)) * 2 ^ (W * j) := by
    rw [add_sub_assoc, u, r, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have p : 0 ≤ ∑ j ∈ range (DD (nn k)), (opT L k v j + (2 ^ B : ℕ)) * (2 : ℤ) ^ (W * j) := sum_nonneg fun j hj => by
    have := (abs_le.mp (bd j (mem_range.mp hj))).1
    exact mul_nonneg (by linarith) (by positivity)
  rw [← t] at p ⊢
  change ((2 ^ B * rp W (DD (nn k)) + upN k X L - dnN k X L : ℕ) : ℤ) = _
  rw [Nat.cast_sub (by have : ((dnN k X L : ℕ) : ℤ) ≤ (2 ^ B * rp W (DD (nn k)) + upN k X L : ℕ) := by push_cast at p ⊢; linarith
                       exact_mod_cast this)]
  push_cast; ring

/-- Linear combination of stored arrays. -/
def cb (k : ℕ) (L : List (ℤ × ℕ)) : ℕ := lcX W (DD (nn k)) (2 ^ B) L
theorem cb_rep {k e e' : ℕ} {V : List (ℤ × (ℕ → ℤ))} {L : List (ℤ × ℕ)} (h : Reps W (DD (nn k)) (2 ^ B) (2 ^ e) V L) (he : e ≤ B) (hw : Nat.ble (Nat.mul (lcW L) (Nat.pow 2 e)) (Nat.pow 2 B) = true)
    (he' : e' < B) (ht : tg k e' (cb k L) = true) : St k e' (lcV V) (cb k L) :=
  tight_rep par (lc_rep par (Nat.pow_le_pow_right (by norm_num) he) le_rfl h (Nat.le_of_ble_eq_true hw)) le_rfl he' (by decide) ht

/-! ### `Φ` -/
def phL (X : Fin 3 → ℤ) (k Y : ℕ) : List (ℤ × ℕ) :=
  [(40 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2), ap (zL X) k Y), (-1, ap (zL X) k (ap (zL X) k (ap (zL X) k Y))), (-sq (un 1 0 k), ap (aL X 0 1) k (ap (aL X 0 1) k (ap (zL X) k Y))),
    (-sq (un 2 0 k), ap (aL X 0 2) k (ap (aL X 0 2) k (ap (zL X) k Y))), (-sq (un 2 1 k), ap (aL X 1 2) k (ap (aL X 1 2) k (ap (zL X) k Y)))]
/-- The stored array of `Φ`. -/
def phN (X : Fin 3 → ℤ) (k Y : ℕ) : ℕ := cb k (phL X k Y)
/-- All bounds used, with one exponent `e`. -/
def phOk (X : Fin 3 → ℤ) (k e Y : ℕ) : Bool :=
  wL (zL X) k e && (wL (aL X 0 1) k e && (wL (aL X 0 2) k e && (wL (aL X 1 2) k e && (tg k e (ap (zL X) k Y) && (tg k e (ap (zL X) k (ap (zL X) k Y)) && (tg k e (ap (zL X) k (ap (zL X) k (ap (zL X) k Y))) &&
    (tg k e (ap (aL X 0 1) k (ap (zL X) k Y)) && (tg k e (ap (aL X 0 1) k (ap (aL X 0 1) k (ap (zL X) k Y))) && (tg k e (ap (aL X 0 2) k (ap (zL X) k Y)) && (tg k e (ap (aL X 0 2) k (ap (aL X 0 2) k (ap (zL X) k Y))) &&
      (tg k e (ap (aL X 1 2) k (ap (zL X) k Y)) && (tg k e (ap (aL X 1 2) k (ap (aL X 1 2) k (ap (zL X) k Y))) && (Nat.ble (Nat.mul (lcW (phL X k Y)) (Nat.pow 2 e)) (Nat.pow 2 B) && tg k e (phN X k Y))))))))))))))

theorem phi_rep {X : Fin 3 → ℤ} {k e Y : ℕ} {v : ℕ → ℕ → ℤ} (hk : k < 7) (he : e < B) (h : St k e (v k) Y) (hc : phOk X k e Y = true) : St k e (phiV X v k) (phN X k Y) := by
  unfold phOk at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨w0, w1, w2, w3, t1, t2, t3, a1, a2, b1, b2, c1, c2, wl, tf⟩ := hc
  have z1 := ap_rep hk h he.le w0 he t1
  have z2 := ap_rep hk z1 he.le w0 he t2
  have z3 := ap_rep hk z2 he.le w0 he t3
  have x1 := ap_rep hk (ap_rep hk z1 he.le w1 he a1) he.le w1 he a2
  have x2 := ap_rep hk (ap_rep hk z1 he.le w2 he b1) he.le w2 he b2
  have x3 := ap_rep hk (ap_rep hk z1 he.le w3 he c1) he.le w3 he c2
  have r := cb_rep (V := [(40 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2), _), (-1, _), (-sq (un 1 0 k), _), (-sq (un 2 0 k), _), (-sq (un 2 1 k), _)]) (L := phL X k Y)
    (.cons z1 (.cons z3 (.cons x1 (.cons x2 (.cons x3 .nil))))) he.le wl he tf
  refine rep_congr r fun j _ => ?_
  unfold phiV lcV; simp only [lcV]; ring

#print axioms ap_rep
#print axioms phi_rep
end FCP.BlockArrays
