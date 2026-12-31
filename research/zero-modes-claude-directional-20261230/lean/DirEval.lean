import DirArrays

/-! LOCAL CANDIDATE, not qualified. Checks of stored arrays for all seven blocks at once, with bound `2^46`.

`StA v A`: the literals `A k` store the arrays `v k`. One Boolean check for each operation: a contraction (`opC`), a signed combination (`cmC`),
the derivative step (`dC`), the commutator (`wC`), the six-term start for `H₃` (`dhC`), the array of the potential operator (`vaC`, `vaD`). `dtC` is the
check of one total pairing. -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace FCP.BlockArrays
noncomputable section
open Finset FCP.BFSSFixed52 FCP.DigitArrays FCP.WardDiag

abbrev Ar := ℕ → ℕ
def StA (v : ℕ → ℕ → ℤ) (A : Ar) : Prop := ∀ k < 7, St k 46 (v k) (A k)
def al7 (f : ℕ → Bool) : Bool := f 0 && (f 1 && (f 2 && (f 3 && (f 4 && (f 5 && f 6)))))
theorem al7_get {f : ℕ → Bool} (h : al7 f = true) : ∀ k < 7, f k = true := by
  unfold al7 at h; simp only [Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  exact all7 (P := fun k => f k = true) h0 h1 h2 h3 h4 h5 h6

abbrev Li := List (ℤ × Fin 3 × Fin 3)
def opk1 (L : Li) (k A : ℕ) : Bool := wL L k 46 && tg k 46 (ap L k A)
theorem op1 {L : Li} {k A : ℕ} {v : ℕ → ℤ} (hk : k < 7) (h : St k 46 v A) (c : opk1 L k A = true) : St k 46 (opT L k v) (ap L k A) := by
  unfold opk1 at c; rw [Bool.and_eq_true] at c
  exact ap_rep hk h (by decide) c.1 (by decide) c.2
def cmk1 (k : ℕ) (c c' : ℤ) (A A' : ℕ) : Bool := Nat.ble (Nat.mul (Nat.add c.natAbs c'.natAbs) (Nat.pow 2 46)) (Nat.pow 2 B) && tg k 46 (cb k [(c, A), (c', A')])
theorem cm1 {k A A' : ℕ} {c c' : ℤ} {v v' : ℕ → ℤ} (hk : k < 7) (h : St k 46 v A) (h' : St k 46 v' A') (t : cmk1 k c c' A A' = true) : St k 46 (fun i => c * v i + c' * v' i) (cb k [(c, A), (c', A')]) := by
  unfold cmk1 at t; rw [Bool.and_eq_true] at t
  have r := cb_rep (V := [(c, v), (c', v')]) (L := [(c, A), (c', A')]) (.cons h (.cons h' .nil)) (by decide) (by
    have w : lcW [(c, A), (c', A')] = Nat.add c.natAbs c'.natAbs := by change c.natAbs + (c'.natAbs + 0) = _; rfl
    rw [w]; exact t.1) (by decide) t.2
  refine rep_congr r fun j _ => ?_
  change c * v j + c' * v' j = c * v j + (c' * v' j + 0); ring
theorem beq_st {k X Y : ℕ} {v : ℕ → ℤ} (h : St k 46 v X) (e : Nat.beq X Y = true) : St k 46 v Y := Nat.eq_of_beq_eq_true e ▸ h

/-! ### The checks -/
def opC (L : Li) (A R : Ar) : Bool := al7 fun k => opk1 L k (A k) && Nat.beq (ap L k (A k)) (R k)
theorem StA.op {v : ℕ → ℕ → ℤ} {A R : Ar} {L : Li} (h : StA v A) (c : opC L A R = true) : StA (fun k => opT L k (v k)) R := fun k hk => by
  have t := al7_get c k hk; rw [Bool.and_eq_true] at t
  exact beq_st (op1 hk (h k hk) t.1) t.2
/-- `K_j c + Z d`, from the stored `K_j c`. -/
def dC (X : Fin 3 → ℤ) (K D R : Ar) : Bool := al7 fun k => opk1 (zL X) k (D k) && (cmk1 k 1 1 (K k) (ap (zL X) k (D k)) && Nat.beq (cb k [(1, K k), (1, ap (zL X) k (D k))]) (R k))
theorem StA.d {f : Family} {X : Fin 3 → ℤ} {j : Fin 3} {p : ℕ} {K D R : Ar} (hK : StA (fun k => opT (kL j) k (ca (f, p) X k)) K) (hD : StA (dz f X j p) D) (c : dC X K D R = true) : StA (dz f X j (p + 1)) R := fun k hk => by
  have t := al7_get c k hk; rw [Bool.and_eq_true, Bool.and_eq_true] at t
  refine rep_congr (beq_st (cm1 hk (hK k hk) (op1 hk (hD k hk) t.1) t.2.1) t.2.2) fun i _ => ?_
  change opT (kL j) k (ca (f, p) X k) i + opT (zL X) k (dz f X j p k) i = _; ring
/-- The first derivative array of the seed is `K_j c_0`. -/
theorem StA.d0 {X : Fin 3 → ℤ} {j : Fin 3} {K : Ar} (hK : StA (fun k => opT (kL j) k (ca (.S, 0) X k)) K) : StA (dz .S X j 1) K := fun k hk =>
  rep_congr (hK k hk) fun i _ => by
    change opT (kL j) k (ca (.S, 0) X k) i + opT (zL X) k (fun _ => 0) i = _
    rw [opT_eq hk (zL X)]
    have z (M : Mat) (N s : ℕ) : lv M N s (fun _ => 0) i = 0 := by unfold lv rowV; simp
    have z' : ∀ L : List (ℕ × Mat), sumV (nn k) L (fun _ => 0) i = 0 := fun L => by unfold sumV; simp [z]
    simp [z']
/-- `Z (K_j c_p) - K_j c_(p+1)`, from the stored `K_j c`. -/
def wC (X : Fin 3 → ℤ) (K K' R : Ar) : Bool := al7 fun k => opk1 (zL X) k (K k) && (cmk1 k 1 (-1) (ap (zL X) k (K k)) (K' k) && Nat.beq (cb k [(1, ap (zL X) k (K k)), (-1, K' k)]) (R k))
theorem StA.w {f : Family} {X : Fin 3 → ℤ} {j : Fin 3} {p : ℕ} {K K' R : Ar} (hK : StA (fun k => opT (kL j) k (ca (f, p) X k)) K) (hK' : StA (fun k => opT (kL j) k (ca (f, p + 1) X k)) K') (c : wC X K K' R = true) : StA (wz (f, p) X j) R := fun k hk => by
  have t := al7_get c k hk; rw [Bool.and_eq_true, Bool.and_eq_true] at t
  refine rep_congr (beq_st (cm1 hk (op1 hk (hK k hk) t.1) (hK' k hk) t.2.1) t.2.2) fun i _ => ?_
  change opT (zL X) k (opT (kL j) k (ca (f, p) X k)) i - opT (kL j) k (ca (f, p + 1) X k) i = _; ring

def dhL (X : Fin 3 → ℤ) (j : Fin 3) (k : ℕ) : List (ℤ × ℕ) :=
  [(dtz X j 1 0, UL 0 1 k), (dtz X j 2 0, UL 0 2 k), (dtz X j 0 1, UL 1 0 k), (dtz X j 2 1, UL 1 2 k), (dtz X j 0 2, UL 2 0 k), (dtz X j 1 2, UL 2 1 k)]
def dhC (X : Fin 3 → ℤ) (j : Fin 3) (R : Ar) : Bool := al7 fun k => Nat.ble (Nat.mul (lcW (dhL X j k)) (Nat.pow 2 6)) (Nat.pow 2 B) && (tg k 46 (cb k (dhL X j k)) && Nat.beq (cb k (dhL X j k)) (R k))
theorem StA.dh {X : Fin 3 → ℤ} {j : Fin 3} {R : Ar} (c : dhC X j R = true) : StA (dz .H3 X j 0) R := fun k hk => by
  have t := al7_get c k hk; rw [Bool.and_eq_true, Bool.and_eq_true] at t
  have u (c d : Fin 3) (n : c ≠ d) := u_rep n hk
  have r := cb_rep (V := [(dtz X j 1 0, uV 0 1 k), (dtz X j 2 0, uV 0 2 k), (dtz X j 0 1, uV 1 0 k), (dtz X j 2 1, uV 1 2 k), (dtz X j 0 2, uV 2 0 k), (dtz X j 1 2, uV 2 1 k)]) (L := dhL X j k)
    (.cons (u 0 1 (by decide)) (.cons (u 0 2 (by decide)) (.cons (u 1 0 (by decide)) (.cons (u 1 2 (by decide)) (.cons (u 2 0 (by decide)) (.cons (u 2 1 (by decide)) .nil)))))) (by decide) t.1 (by decide) t.2.1
  refine beq_st (rep_congr r fun i _ => ?_) t.2.2
  change dhV X j k i = _; unfold dhV; simp only [lcV]; ring

/-- The array of the potential operator: `o (24 - 8 k) c - L c`. -/
def va (o : ℤ) (L : Li) (b : Co2) (X : Fin 3 → ℤ) (k i : ℕ) : ℤ := o * (24 - 8 * (k : ℤ)) * ca b X k i - opT L k (ca b X k) i
def vaC (o : ℤ) (L : Li) (A R : Ar) : Bool := al7 fun k => opk1 L k (A k) && (cmk1 k (o * (24 - 8 * Int.ofNat k)) (-1) (A k) (ap L k (A k)) && Nat.beq (cb k [(o * (24 - 8 * Int.ofNat k), A k), (-1, ap L k (A k))]) (R k))
theorem StA.va {b : Co2} {X : Fin 3 → ℤ} {o : ℤ} {L : Li} {A R : Ar} (h : StA (ca b X) A) (c : vaC o L A R = true) : StA (va o L b X) R := fun k hk => by
  have t := al7_get c k hk; rw [Bool.and_eq_true, Bool.and_eq_true] at t
  refine rep_congr (beq_st (cm1 hk (h k hk) (op1 hk (h k hk) t.1) t.2.1) t.2.2) fun i _ => ?_
  change o * (24 - 8 * (k : ℤ)) * ca b X k i - opT L k (ca b X k) i = o * (24 - 8 * (k : ℤ)) * ca b X k i + -1 * opT L k (ca b X k) i; ring

/-- The same for larger coefficients: bound `2^e` on the core, and `2^47` for the contraction in the blocks `2, 4`. -/
def nk (k : ℕ) : ℕ := bif Nat.beq k 2 || Nat.beq k 4 then 47 else 46
theorem nk_le : ∀ k < 7, 46 ≤ nk k ∧ nk k < B := by decide
def cmk2 (k n : ℕ) (c c' : ℤ) (A A' : ℕ) : Bool := Nat.ble (Nat.mul (Nat.add c.natAbs c'.natAbs) (Nat.pow 2 n)) (Nat.pow 2 B) && tg k 46 (cb k [(c, A), (c', A')])
theorem cm2 {k n A A' : ℕ} {c c' : ℤ} {v v' : ℕ → ℤ} (hk : k < 7) (hn : n < B) (h : St k n v A) (h' : St k n v' A') (t : cmk2 k n c c' A A' = true) : St k 46 (fun i => c * v i + c' * v' i) (cb k [(c, A), (c', A')]) := by
  unfold cmk2 at t; rw [Bool.and_eq_true] at t
  have r := cb_rep (V := [(c, v), (c', v')]) (L := [(c, A), (c', A')]) (.cons h (.cons h' .nil)) hn.le (by
    have w : lcW [(c, A), (c', A')] = Nat.add c.natAbs c'.natAbs := by change c.natAbs + (c'.natAbs + 0) = _; rfl
    rw [w]; exact t.1) (by decide) t.2
  refine rep_congr r fun j _ => ?_
  change c * v j + c' * v' j = c * v j + (c' * v' j + 0); ring
def vaD (e : ℕ) (o : ℤ) (L : Li) (A R : Ar) : Bool := Nat.ble (Nat.succ e) 46 && al7 fun k => (tg k e (A k) && (wL L k e && tg k (nk k) (ap L k (A k)))) &&
  (cmk2 k (nk k) (o * (24 - 8 * Int.ofNat k)) (-1) (A k) (ap L k (A k)) && Nat.beq (cb k [(o * (24 - 8 * Int.ofNat k), A k), (-1, ap L k (A k))]) (R k))
theorem StA.vb {b : Co2} {X : Fin 3 → ℤ} {e : ℕ} {o : ℤ} {L : Li} {A R : Ar} (h : StA (ca b X) A) (c : vaD e o L A R = true) : StA (FCP.BlockArrays.va o L b X) R := fun k hk => by
  unfold vaD at c; rw [Bool.and_eq_true] at c
  have he : e < 46 := Nat.le_of_ble_eq_true c.1
  have t := al7_get c.2 k hk; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at t
  have hB : e < B := he.trans (by decide)
  obtain ⟨n1, n2⟩ := nk_le k hk
  have i := tight_rep par (h k hk) (Nat.pow_le_pow_right (by norm_num) (by decide)) hB (by decide) t.1.1
  have r := ap_rep hk i hB.le t.1.2.1 n2 t.1.2.2
  refine rep_congr (beq_st (cm2 hk n2 (rep_mono (h k hk) (Nat.pow_le_pow_right (by norm_num) n1)) r t.2.1) t.2.2) fun i _ => ?_
  change o * (24 - 8 * (k : ℤ)) * ca b X k i - opT L k (ca b X k) i = o * (24 - 8 * (k : ℤ)) * ca b X k i + -1 * opT L k (ca b X k) i; ring

/-- The cores: `ca (f, p + 1) = Z ca (f, p)`. -/
theorem StA.c {f : Family} {p : ℕ} {X : Fin 3 → ℤ} {A R : Ar} (h : StA (ca (f, p) X) A) (c : opC (zL X) A R = true) : StA (ca (f, p + 1) X) R := fun k hk => by
  have r := h.op c k hk; rw [ca_succ]; exact r
theorem StA.seed (X : Fin 3 → ℤ) : StA (ca (.S, 0) X) fun k => XX k := fun k hk => rep_mono (seed_rep hk) (Nat.pow_le_pow_right (by norm_num) (by decide))

/-! ### Pairings -/
def dt7 (A R : Ar) : ℤ := dott 0 46 (A 0) (rvv 0 (R 0)) + (dott 1 46 (A 1) (rvv 1 (R 1)) + (dott 2 46 (A 2) (rvv 2 (R 2)) + (dott 3 46 (A 3) (rvv 3 (R 3)) + (dott 4 46 (A 4) (rvv 4 (R 4)) + (dott 5 46 (A 5) (rvv 5 (R 5)) + dott 6 46 (A 6) (rvv 6 (R 6)))))))
def dtC (A R : Ar) (T : ℤ) : Bool := decide (dt7 A R = T)
theorem StA.dot {u v : ℕ → ℕ → ℤ} {A R : Ar} {T : ℤ} (h : StA u A) (h' : StA v R) (c : dtC A R T = true) : tD u v = T := by
  have t := of_decide_eq_true c
  rw [← t]; unfold tD dt7
  have e (k) (hk : k < 7) := st_dot hk (by decide) (h k hk) (h' k hk)
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide)]; ring

#print axioms StA.d
#print axioms StA.d0
#print axioms StA.w
#print axioms StA.dh
#print axioms StA.va
#print axioms StA.vb
#print axioms StA.dot
end
end FCP.BlockArrays
