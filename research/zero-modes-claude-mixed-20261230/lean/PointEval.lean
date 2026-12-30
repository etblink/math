import CoreValue

/-! LOCAL CANDIDATE, not qualified. Kernel evaluation of the Gram sums at one integer point.

Stored arrays: `A` for `Φ`, `D` for `H₃`, `C, E` for `Z^5` of them, `G` for `Z^8` of the seed. `chk` runs over a list of
triples `(i, t, j)`: `Z^t` of the family `fm i` against the stored array `j`, which is `Z^(pw j)` of `fm j`.
**`gs_of`**: checked tables for the seven block occupations give the integers `Gs`. -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace FCP.BlockArrays
noncomputable section
open FCP.BFSSFixed52 FCP.DigitArrays
open Finset

/-- `Z^n` of an expression. -/
def zE (X : Fin 3 → ℤ) : ℕ → Ex → Ex | 0, e => e | n + 1, e => .o (zL X) (zE X n e)
theorem zE_sem (f : ℕ → ℕ → ℕ → ℤ) (X : Fin 3 → ℤ) (e : Ex) (k : ℕ) : ∀ n, sem f (zE X n e) k = zp X n k (sem f e k)
  | 0 => rfl
  | n + 1 => by
    change opT (zL X) k (sem f (zE X n e) k) = _
    rw [zE_sem f X e k n]; unfold zp; rw [Function.iterate_succ_apply']

/-- Family and power of a stored array. -/
def fm : ℕ → Family | 0 => .S | 1 => .Phi | 2 => .Phi | 3 => .H3 | 4 => .H3 | _ => .S
def pw' : ℕ → ℕ | 0 => 0 | 1 => 0 | 2 => 5 | 3 => 0 | 4 => 5 | _ => 8
/-- The six base arrays. -/
def fB (X : Fin 3 → ℤ) (i k : ℕ) : ℕ → ℤ := zp X (pw' i) k (cA (fm i) X k)
def FB (k A C D E G : ℕ) : ℕ → ℕ | 0 => XX k | 1 => A | 2 => C | 3 => D | 4 => E | _ => G
def F1 (k A D : ℕ) : ℕ → ℕ | 0 => XX k | 1 => A | _ => D
def f1 (X : Fin 3 → ℤ) : ℕ → ℕ → ℕ → ℤ | 0 => seedV | 1 => phiV X seedV | _ => h3V X

/-! ### Sources -/
def h3L (X : Fin 3 → ℤ) (k : ℕ) : List (ℤ × ℕ) :=
  [(tz X 1 0, UL 0 1 k), (tz X 2 0, UL 0 2 k), (tz X 0 1, UL 1 0 k), (tz X 2 1, UL 1 2 k), (tz X 0 2, UL 2 0 k), (tz X 1 2, UL 2 1 k)]
def h3N (X : Fin 3 → ℤ) (k : ℕ) : ℕ := cb k (h3L X k)
def pA (X : Fin 3 → ℤ) (k A : ℕ) : Bool := phOk X k 40 (XX k) && Nat.beq (phN X k (XX k)) A
def pD (X : Fin 3 → ℤ) (k D : ℕ) : Bool := (Nat.ble (Nat.mul (lcW (h3L X k)) (Nat.pow 2 6)) (Nat.pow 2 B) && tg k 40 (h3N X k)) && Nat.beq (h3N X k) D

theorem A_rep {X : Fin 3 → ℤ} {k A : ℕ} (hk : k < 7) (h : pA X k A = true) : St k 46 (phiV X seedV k) A := by
  unfold pA at h; rw [Bool.and_eq_true] at h
  have r := phi_rep (v := seedV) hk (by decide : 40 < B) (rep_mono (seed_rep hk) (Nat.pow_le_pow_right (by norm_num) (by decide))) h.1
  rw [Nat.eq_of_beq_eq_true h.2] at r
  exact rep_mono r (Nat.pow_le_pow_right (by norm_num) (by decide))
theorem D_rep {X : Fin 3 → ℤ} {k D : ℕ} (hk : k < 7) (h : pD X k D = true) : St k 46 (h3V X k) D := by
  unfold pD at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have u (c d : Fin 3) (n : c ≠ d) := u_rep n hk
  have r := cb_rep (V := [(tz X 1 0, uV 0 1 k), (tz X 2 0, uV 0 2 k), (tz X 0 1, uV 1 0 k), (tz X 2 1, uV 1 2 k), (tz X 0 2, uV 2 0 k), (tz X 1 2, uV 2 1 k)]) (L := h3L X k)
    (.cons (u 0 1 (by decide)) (.cons (u 0 2 (by decide)) (.cons (u 1 0 (by decide)) (.cons (u 1 2 (by decide)) (.cons (u 2 0 (by decide)) (.cons (u 2 1 (by decide)) .nil)))))) (by decide) h.1.1 (by decide) h.1.2
  have r' : St k 40 (h3V X k) (h3N X k) := rep_congr r fun j _ => by unfold h3V; simp only [lcV]; ring
  rw [Nat.eq_of_beq_eq_true h.2] at r'
  exact rep_mono r' (Nat.pow_le_pow_right (by norm_num) (by decide))

theorem F1_rep {X : Fin 3 → ℤ} {k A D : ℕ} (hk : k < 7) (hA : pA X k A = true) (hD : pD X k D = true) (i : ℕ) : St k 46 (f1 X i k) (F1 k A D i) := by
  match i with
  | 0 => exact rep_mono (seed_rep hk) (Nat.pow_le_pow_right (by norm_num) (by decide))
  | 1 => exact A_rep hk hA
  | i + 2 => exact D_rep hk hD

/-- A stored power. -/
def pZ (X : Fin 3 → ℤ) (k A D n i C : ℕ) : Bool := ok (F1 k A D) k 46 (zE X n (.b i)) && Nat.beq (vl (F1 k A D) k (zE X n (.b i))) C
theorem Z_rep {X : Fin 3 → ℤ} {k A D n i C : ℕ} (hk : k < 7) (hA : pA X k A = true) (hD : pD X k D = true) (h : pZ X k A D n i C = true) : St k 46 (zp X n k (f1 X i k)) C := by
  unfold pZ at h; rw [Bool.and_eq_true] at h
  have r := ex_rep hk (by decide : 46 < B) (F1_rep hk hA hD) (zE X n (.b i)) h.1
  rw [Nat.eq_of_beq_eq_true h.2, zE_sem] at r; exact r

theorem FB_rep {X : Fin 3 → ℤ} {k A C D E G : ℕ} (hk : k < 7) (hA : pA X k A = true) (hD : pD X k D = true) (hC : pZ X k A D 5 1 C = true) (hE : pZ X k A D 5 2 E = true) (hG : pZ X k A D 8 0 G = true)
    (i : ℕ) : St k 46 (fB X i k) (FB k A C D E G i) := by
  match i with
  | 0 => exact F1_rep hk hA hD 0
  | 1 => exact A_rep hk hA
  | 2 => exact Z_rep hk hA hD hC
  | 3 => exact D_rep hk hD
  | 4 => exact Z_rep hk hA hD hE
  | i + 5 => exact Z_rep hk hA hD hG

/-! ### Tables -/
abbrev Sp := List (ℕ × ℕ × ℕ)
def chk (F : ℕ → ℕ) (X : Fin 3 → ℤ) (k : ℕ) : Sp → List ℤ → Bool
  | [], [] => true
  | (i, t, j) :: S, v :: V => (ok F k 46 (zE X t (.b i)) && decide (dott k 46 (vl F k (zE X t (.b i))) (rvv k (F j)) = v)) && chk F X k S V
  | _, _ => false
theorem chk_get {F : ℕ → ℕ} {X : Fin 3 → ℤ} {k : ℕ} (hk : k < 7) (hF : ∀ i, St k 46 (fB X i k) (F i)) : ∀ (S : Sp) (V : List ℤ), chk F X k S V = true → ∀ m < S.length,
    dsum k (zp X (S.getD m (0, 0, 0)).2.1 k (fB X (S.getD m (0, 0, 0)).1 k)) (fB X (S.getD m (0, 0, 0)).2.2 k) = V.getD m 0
  | [], _, _, m, h => absurd h (Nat.not_lt_zero m)
  | _ :: _, [], c, _, _ => absurd c Bool.false_ne_true
  | (i, t, j) :: S, v :: V, c, 0, _ => by
    have c' : ((ok F k 46 (zE X t (.b i)) && decide (dott k 46 (vl F k (zE X t (.b i))) (rvv k (F j)) = v)) && chk F X k S V) = true := c
    rw [Bool.and_eq_true, Bool.and_eq_true] at c'
    have r := ex_rep hk (by decide : 46 < B) hF (zE X t (.b i)) c'.1.1
    rw [zE_sem] at r
    exact (st_dot hk (by decide) r (hF j)).trans (of_decide_eq_true c'.1.2)
  | (i, t, j) :: S, v :: V, c, m + 1, h => by
    have c' : ((ok F k 46 (zE X t (.b i)) && decide (dott k 46 (vl F k (zE X t (.b i))) (rvv k (F j)) = v)) && chk F X k S V) = true := c
    rw [Bool.and_eq_true] at c'
    exact chk_get hk hF S V c'.2 m (Nat.lt_of_succ_lt_succ h)

theorem all7 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ k < 7, P k := by
  intro k hk; interval_cases k <;> assumption
/-- Sources with power zero. -/
def okSp (S : Sp) : Bool := S.all fun r => Nat.beq (pw' r.1) 0
theorem zp_zero (X : Fin 3 → ℤ) (k : ℕ) (v : ℕ → ℤ) : zp X 0 k v = v := rfl

/-- **Gram sums from tables**, one list of triples. -/
theorem gs_of {X : Fin 3 → ℤ} {S : Sp} {V : ℕ → List ℤ} {T : List ℤ} {A C D E G : ℕ → ℕ}
    (hA : ∀ k < 7, pA X k (A k) = true) (hD : ∀ k < 7, pD X k (D k) = true) (hC : ∀ k < 7, pZ X k (A k) (D k) 5 1 (C k) = true) (hE : ∀ k < 7, pZ X k (A k) (D k) 5 2 (E k) = true)
    (hG : ∀ k < 7, pZ X k (A k) (D k) 8 0 (G k) = true) (h : ∀ k < 7, chk (FB k (A k) (C k) (D k) (E k) (G k)) X k S (V k) = true) (s : okSp S = true)
    (t : ∀ m < S.length, ∑ k ∈ range 7, (V k).getD m 0 = T.getD m 0) (m : ℕ) (hm : m < S.length) :
    Gs (fm (S.getD m (0, 0, 0)).1) (fm (S.getD m (0, 0, 0)).2.2) X (S.getD m (0, 0, 0)).2.1 (pw' (S.getD m (0, 0, 0)).2.2) = T.getD m 0 := by
  rw [← t m hm]; unfold Gs
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [← chk_get hk (FB_rep hk (hA k hk) (hD k hk) (hC k hk) (hE k hk) (hG k hk)) S (V k) (h k hk) m hm]
  have z : pw' (S.getD m (0, 0, 0)).1 = 0 := by
    rw [List.getD_eq_getElem _ _ hm]; exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp s _ (List.getElem_mem hm))
  unfold fB; rw [z, zp_zero]

#print axioms gs_of
end
end FCP.BlockArrays
