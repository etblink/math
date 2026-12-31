import ArrayExpr

/-! LOCAL CANDIDATE, not qualified. Packed operators with tables given as data.

`Tb`: a sparse integer matrix together with its groups of equal offset. `gop`: a combination of such matrices, applied to the digits of given strides.
**`gap_rep`**: its packed evaluation, with a bound from the weights. `pad`: change of the base of four digits. `dtg`: inner products for any base. -/

set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace FCP.PackOps
open Finset FCP.DigitArrays FCP.BlockArrays

structure Tb where
  M : Mat
  P : List Grp
  Q : List Grp

/-- Shape and groups. -/
def okT (N : ℕ) (t : Tb) : Bool := okM N t.M t.P t.Q && (Nat.beq t.M.length N && t.M.all fun row => row.all fun q => Nat.ble (Nat.succ q.1) N)
theorem okT_get {N : ℕ} {t : Tb} (h : okT N t = true) : okM N t.M t.P t.Q = true ∧ t.M.length = N ∧ ∀ row ∈ t.M, ∀ q ∈ row, q.1 < N := by
  unfold okT at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1, Nat.eq_of_beq_eq_true h.2.1, fun row hr q hq => Nat.le_of_ble_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h.2.2 row hr) q hq)⟩

/-! ### Masks by doubling -/
/-- `P · Σ_{i<h} 2^(L i)` in `log h` steps. -/
def dup (P L : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, h => bif Nat.beq h 0 then 0 else
      bif Nat.beq (Nat.mod h 2) 0 then Nat.add (dup P L f (Nat.div h 2)) (Nat.shiftLeft (dup P L f (Nat.div h 2)) (Nat.mul L (Nat.div h 2)))
      else Nat.add (Nat.add (dup P L f (Nat.div h 2)) (Nat.shiftLeft (dup P L f (Nat.div h 2)) (Nat.mul L (Nat.div h 2)))) (Nat.shiftLeft P (Nat.mul L (Nat.pred h)))
theorem dup_eq (P L : ℕ) : ∀ f h, h < 2 ^ f → dup P L f h = P * ∑ i ∈ range h, 2 ^ (L * i)
  | 0, h, hh => by have : h = 0 := by simpa using hh
                   subst this; simp [dup]
  | f + 1, h, hh => by
    have two (n : ℕ) : dup P L f n = P * ∑ i ∈ range n, 2 ^ (L * i) → dup P L f n + (dup P L f n) <<< (L * n) = P * ∑ i ∈ range (2 * n), 2 ^ (L * i) := fun e => by
      rw [Nat.shiftLeft_eq, e, two_mul n, sum_range_add, mul_add]; congr 1
      rw [mul_assoc, sum_mul]; congr 1; exact sum_congr rfl fun i _ => by rw [← pow_add]; ring_nf
    by_cases h0 : h = 0
    · subst h0; simp [dup]
    · have ih := two _ (dup_eq P L f (h / 2) (by rw [pow_succ] at hh; omega))
      have n0 : Nat.beq h 0 = false := by cases e : Nat.beq h 0; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h0
      unfold dup; rw [n0]; dsimp only [cond]
      change (bif Nat.beq (h % 2) 0 then dup P L f (h / 2) + dup P L f (h / 2) <<< (L * (h / 2)) else dup P L f (h / 2) + dup P L f (h / 2) <<< (L * (h / 2)) + P <<< (L * (h - 1))) = _
      rw [ih]
      rcases Nat.mod_two_eq_zero_or_one h with e | e
      · rw [e]; dsimp only [Nat.beq, cond]; rw [show 2 * (h / 2) = h by omega]
      · rw [e]; dsimp only [Nat.beq, cond]
        obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
        rw [show 2 * ((n + 1) / 2) = n by omega, Nat.add_sub_cancel, sum_range_succ, mul_add, Nat.shiftLeft_eq]
/-- `Σ_{q ∈ S} (2^(W s) - 1) 2^(W q s)`. -/
def cell (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: S => Nat.add (Nat.shiftLeft (Nat.pred (Nat.shiftLeft 1 (Nat.mul W s))) (Nat.mul W (Nat.mul q s))) (cell s S)
def mskF (N s h : ℕ) (S : List ℕ) : ℕ := dup (cell s S) (Nat.mul W (Nat.mul s N)) 20 h
theorem cell_eq (s : ℕ) : ∀ S : List ℕ, cell s S = (∑ r ∈ range s, (2 ^ W - 1) * 2 ^ (W * r)) * (S.map fun q => 2 ^ (W * (q * s))).sum
  | [] => rfl
  | q :: S => by
    have g : ∑ r ∈ range s, (2 ^ W - 1) * 2 ^ (W * r) = 2 ^ (W * s) - 1 := by
      clear S
      induction s with
      | zero => simp
      | succ s ih =>
        rw [sum_range_succ, ih]
        have a := Nat.two_pow_pos (W * s); have b := Nat.two_pow_pos W
        have e : 2 ^ (W * (s + 1)) = 2 ^ W * 2 ^ (W * s) := by rw [mul_add, mul_one, pow_add, mul_comm]
        rw [e, Nat.sub_mul, one_mul]
        have : 2 ^ (W * s) ≤ 2 ^ W * 2 ^ (W * s) := Nat.le_mul_of_pos_left _ b
        omega
    rw [List.map_cons, List.sum_cons, mul_add, ← cell_eq s S, g]
    change (((1 <<< (W * s)) - 1) <<< (W * (q * s))) + _ = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
theorem mskF_eq {N s h : ℕ} (hN : 0 < N) (hs : 0 < s) (hh : h < 2 ^ 20) (S : List ℕ) : mskF N s h S = msk W (s * N * h) N s S := by
  unfold mskF msk
  rw [dup_eq _ _ _ _ hh, cell_eq]
  change _ = full W (mb W (s * N * h) N s) * pw W s S
  rw [full_eq par.pos hN hs, pw_eq par.pos hN hs, mul_assoc, mul_comm _ (∑ i ∈ range h, _), ← mul_assoc]
  refine congrArg (· * _) ?_
  simp only [ite_mul, zero_mul]
  have e (F : ℕ → ℕ) : ∑ j ∈ range (s * N * h), F j = ∑ i ∈ range h, ∑ r ∈ range (s * N), F (s * N * i + r) := by
    induction h with
    | zero => simp
    | succ h ih => rw [Nat.mul_succ, sum_range_add, ih (by omega), sum_range_succ]
  rw [e, mul_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [show s * (n + 1) = s + s * n by ring, sum_range_add, sum_eq_zero (s := range (s * n)), add_zero, mul_sum]
  · refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.mp hr
    have : ((s + s * n) * i + r) / s % (n + 1) = 0 := by
      rw [show (s + s * n) * i + r = s * ((n + 1) * i) + r by ring, Nat.mul_add_div hs, Nat.div_eq_of_lt hr, add_zero, Nat.mul_mod_right]
    rw [ite_eq_left this, Nat.mul_add, pow_add, show W * ((s + s * n) * i) = W * (s * (n + 1)) * i by ring]
    change 2 ^ (W * (s * (n + 1)) * i) * _ = _; ring
  · intro r hr
    have hr := mem_range.mp hr
    refine ite_eq_right fun z => ?_
    have a : ((s + s * n) * i + (s + r)) / s = (n + 1) * i + (1 + r / s) := by
      rw [show (s + s * n) * i + (s + r) = s * ((n + 1) * i + 1) + r by ring, Nat.mul_add_div hs]; ring
    have b : r / s < n := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [mul_comm]; exact hr)
    rw [a, Nat.mul_add_mod] at z; generalize r / s = w at *; rw [Nat.mod_eq_of_lt (by omega)] at z; omega

theorem sum_sub {α : Type*} (f g : α → ℤ) : ∀ L : List α, (L.map fun e => f e - g e).sum = (L.map f).sum - (L.map g).sum
  | [] => rfl
  | e :: L => by rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, sum_sub f g L]; ring

abbrev TL := List (ℤ × Tb)
/-- A combination of matrices on the digits of the strides `S`; a stride comes with the number of its periods. -/
def gop (N : ℕ) (S : List (ℕ × ℕ)) (L : TL) (v : ℕ → ℤ) (j : ℕ) : ℤ := (L.map fun e => e.1 * sumV N (S.map fun s => (s.1, e.2.M)) v j).sum
theorem gop_nil (N S v j) : gop N S [] v j = 0 := rfl
theorem gop_cons (N S e L v j) : gop N S (e :: L) v j = e.1 * sumV N (S.map fun s => (s.1, e.2.M)) v j + gop N S L v j := by unfold gop; rw [List.map_cons, List.sum_cons]

/-! ### The packed evaluation -/
def grF (N s h X : ℕ) : List Grp → ℕ
  | [] => 0
  | g :: G => Nat.add (mvg W s g (Nat.land X (mskF N s h g.2.2))) (grF N s h X G)
section Pack
variable (N : ℕ) (S : List (ℕ × ℕ)) (R : ℕ)
def tP (t : Tb) (X : ℕ) : ℕ := (S.map fun s => Nat.add (grF N s.1 s.2 X t.P) (grF N s.1 s.2 R t.Q)).foldr Nat.add 0
def tQ (t : Tb) (X : ℕ) : ℕ := (S.map fun s => Nat.add (grF N s.1 s.2 X t.Q) (grF N s.1 s.2 R t.P)).foldr Nat.add 0
def gU (X : ℕ) : TL → ℕ
  | [] => 0
  | (.ofNat 0, _) :: L => gU X L
  | (.ofNat (n + 1), t) :: L => Nat.add (mul1 (n + 1) (tP N S R t X)) (gU X L)
  | (.negSucc n, t) :: L => Nat.add (mul1 (n + 1) (tQ N S R t X)) (gU X L)
def gL (X : ℕ) : TL → ℕ
  | [] => 0
  | (.ofNat 0, _) :: L => gL X L
  | (.ofNat (n + 1), t) :: L => Nat.add (mul1 (n + 1) (tQ N S R t X)) (gL X L)
  | (.negSucc n, t) :: L => Nat.add (mul1 (n + 1) (tP N S R t X)) (gL X L)
end Pack
/-- The array of zeros. -/
def zr (D : ℕ) : ℕ := Nat.mul (2 ^ B) (rp W D)
/-- The packed evaluation. `R` is the array of zeros. -/
def gap (N : ℕ) (S : List (ℕ × ℕ)) (R : ℕ) (L : TL) (X : ℕ) : ℕ := Nat.sub (Nat.add R (gU N S R X L)) (gL N S R X L)
/-- Weight of a combination on one stride. -/
def gW : TL → ℕ
  | [] => 0
  | (c, t) :: L => Nat.add (Nat.mul c.natAbs (mw t.M)) (gW L)
/-- Admissible strides. -/
def okS2 (D N : ℕ) (S : List (ℕ × ℕ)) : Prop := ∀ s ∈ S, 0 < s.1 ∧ D = s.1 * N * s.2 ∧ s.2 < 2 ^ 20

section Proofs
variable {N D : ℕ} {S : List (ℕ × ℕ)} (hN : 0 < N) (hS : okS2 D N S)
theorem zr_dig (D : ℕ) : zr D = ∑ j ∈ range D, (fun _ => 2 ^ B) j * 2 ^ (W * j) := by unfold zr; rw [rp_eq par.pos]; exact mul_sum _ _ _
include hN in
theorem grF_eq {s h : ℕ} (hs : 0 < s) (hh : h < 2 ^ 20) (X : ℕ) : ∀ G, grF N s h X G = grpS W (s * N * h) N s X G
  | [] => rfl
  | g :: G => by
    change mvg W s g (Nat.land X (mskF N s h g.2.2)) + grF N s h X G = grpN W (s * N * h) N s X g + grpS W (s * N * h) N s X G
    rw [grF_eq hs hh X G, mskF_eq hN hs hh]; rfl
include hN hS
theorem t_pair {t : Tb} (ht : okT N t = true) {m X : ℕ} {v : ℕ → ℤ} (h : Rep W D (2 ^ B) m v X) (hm : m ≤ 2 ^ B) :
    (tP N S (zr D) t X : ℤ) - tQ N S (zr D) t X = ∑ j ∈ range D, sumV N (S.map fun s => (s.1, t.M)) v j * 2 ^ (W * j) := by
  obtain ⟨g, l, q⟩ := okT_get ht
  induction S with
  | nil => change ((0 : ℕ) : ℤ) - (0 : ℕ) = _; rw [sum_eq_zero fun j _ => by change 0 * _ = (0 : ℤ); ring]; rfl
  | cons s S ih =>
    have ih := ih fun s' hs => hS s' (List.mem_cons_of_mem _ hs)
    obtain ⟨hs, hD, hh⟩ := hS s List.mem_cons_self
    have e1 : (tP N (s :: S) (zr D) t X : ℤ) = (grF N s.1 s.2 X t.P + grF N s.1 s.2 (zr D) t.Q : ℕ) + tP N S (zr D) t X := Nat.cast_add _ _
    have e2 : (tQ N (s :: S) (zr D) t X : ℤ) = (grF N s.1 s.2 X t.Q + grF N s.1 s.2 (zr D) t.P : ℕ) + tQ N S (zr D) t X := Nat.cast_add _ _
    have sv (j) : sumV N ((s :: S).map fun s => (s.1, t.M)) v j = lv t.M N s.1 v j + sumV N (S.map fun s => (s.1, t.M)) v j := by unfold sumV; rw [List.map_cons, List.map_cons, List.sum_cons]
    have key : ((grF N s.1 s.2 X t.P + grF N s.1 s.2 (zr D) t.Q : ℕ) : ℤ) - (grF N s.1 s.2 X t.Q + grF N s.1 s.2 (zr D) t.P : ℕ) = ∑ j ∈ range D, lv t.M N s.1 v j * 2 ^ (W * j) := by
      clear ih e1 e2 sv
      obtain ⟨s, n⟩ := s
      dsimp only at hs hD hh ⊢
      subst hD
      have a := level_pair par.pos hN hs (dg_lt par h.bd hm) (h := n) g q l
      have b := level_pair par.pos hN hs (d := fun _ => 2 ^ B) (fun _ => by decide) (h := n) g q l
      rw [← rep_nat h hm] at a
      rw [← zr_dig] at b
      simp only [grF_eq hN hs hh]
      push_cast
      have : ∑ j ∈ range (s * N * n), lv t.M N s v j * (2 : ℤ) ^ (W * j) = ∑ j ∈ range (s * N * n), lv t.M N s (fun j => (dg (s * N * n) (2 ^ B) v j : ℤ)) j * 2 ^ (W * j) - ∑ j ∈ range (s * N * n), lv t.M N s (fun _ => ((2 ^ B : ℕ) : ℤ)) j * 2 ^ (W * j) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun j hj => ?_
        rw [← sub_mul]; refine congrArg (· * _) ?_
        have hj := mem_range.mp hj
        have hl' : j / s % N < t.M.length := by rw [l]; exact Nat.mod_lt _ hN
        unfold lv
        have hr : ∀ e ∈ t.M.getD (j / s % N) [], e.1 < N := fun e he => q _ (by rw [List.getD_eq_getElem _ _ hl']; exact List.getElem_mem hl') e he
        generalize t.M.getD (j / s % N) [] = row at hr
        unfold rowV
        rw [← sum_sub]
        refine congrArg List.sum (List.map_congr_left fun e he => ?_)
        have lt : j - j / s % N * s + e.1 * s < s * N * n := by
          have z : (j - j / s % N * s) / s % N = 0 := by
            have : (j - j / s % N * s) / s = j / s - j / s % N := by rw [mul_comm, Nat.sub_mul_div]
            rw [this]; exact (Nat.dvd_iff_mod_eq_zero).mp (Nat.dvd_sub_mod _)
          have u := split N s n hN hs fun i => if i < s * N * n then 0 else 1
          rw [sum_eq_zero fun i hi => ite_eq_left (mem_range.mp hi)] at u
          have k := (sum_eq_zero_iff.mp u.symm) (j - j / s % N * s) (mem_filter.mpr ⟨mem_range.mpr (by omega), z⟩)
          have k2 := (sum_eq_zero_iff.mp k) e.1 (mem_range.mpr (hr e he))
          by_contra c; rw [ite_eq_right c] at k2; exact absurd k2 one_ne_zero
        dsimp only; rw [dg_cast h.bd hm lt]; push_cast; ring
      rw [this, ← a, ← b]; ring
    rw [e1, e2]
    simp only [sv, add_mul, sum_add_distrib]
    rw [← key, ← ih]; ring
theorem t_bd {t : Tb} (ht : okT N t = true) {m X : ℕ} {v : ℕ → ℤ} (h : Rep W D (2 ^ B) m v X) (hm : m ≤ 2 ^ B) (j : ℕ) (hj : j < D) :
    |sumV N (S.map fun s => (s.1, t.M)) v j| ≤ (S.length * mw t.M * m : ℕ) := by
  obtain ⟨g, l, q⟩ := okT_get ht
  have k : okL D N (S.map fun s => (s.1, t.M)) := fun e he => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    exact ⟨(hS s hs).1, ⟨s.2, (hS s hs).2.1⟩, l, q⟩
  have w : wtL (S.map fun s => (s.1, t.M)) = S.length * mw t.M := by
    unfold wtL; rw [List.map_map]; clear k hS; induction S with
    | nil => simp
    | cons a S ih => rw [List.map_cons, List.sum_cons, ih]; dsimp only [Function.comp_apply]; rw [List.length_cons]; ring
  have := (sum_eq par hN h hm _ k).2 j hj
  rw [w] at this; exact_mod_cast this
theorem gUL {m X : ℕ} {v : ℕ → ℤ} (h : Rep W D (2 ^ B) m v X) (hm : m ≤ 2 ^ B) : ∀ L : TL, (∀ e ∈ L, okT N e.2 = true) →
    (gU N S (zr D) X L : ℤ) - gL N S (zr D) X L = ∑ j ∈ range D, gop N S L v j * 2 ^ (W * j)
  | [], _ => by change ((0 : ℕ) : ℤ) - (0 : ℕ) = _; rw [sum_eq_zero fun j _ => by rw [gop_nil, zero_mul]]; rfl
  | (c, t) :: L, k => by
    have ih := gUL h hm L fun e he => k e (List.mem_cons_of_mem _ he)
    have p := t_pair hN hS (k _ List.mem_cons_self) h hm
    have s : ∑ j ∈ range D, gop N S ((c, t) :: L) v j * 2 ^ (W * j) = c * ((tP N S (zr D) t X : ℤ) - tQ N S (zr D) t X) + ((gU N S (zr D) X L : ℤ) - gL N S (zr D) X L) := by
      rw [ih, p, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [gop_cons]; ring
    rw [s]
    match c with
    | .ofNat 0 => change (gU N S (zr D) X L : ℤ) - gL N S (zr D) X L = (0 : ℤ) * _ + _; ring
    | .ofNat (n + 1) =>
      change ((mul1 (n + 1) (tP N S (zr D) t X) + gU N S (zr D) X L : ℕ) : ℤ) - (mul1 (n + 1) (tQ N S (zr D) t X) + gL N S (zr D) X L : ℕ) = ((n + 1 : ℕ) : ℤ) * _ + _
      rw [mul1_eq, mul1_eq]; push_cast; ring
    | .negSucc n =>
      change ((mul1 (n + 1) (tQ N S (zr D) t X) + gU N S (zr D) X L : ℕ) : ℤ) - (mul1 (n + 1) (tP N S (zr D) t X) + gL N S (zr D) X L : ℕ) = Int.negSucc n * _ + _
      rw [mul1_eq, mul1_eq, Int.negSucc_eq]; push_cast; ring
theorem g_bd {m X : ℕ} {v : ℕ → ℤ} (h : Rep W D (2 ^ B) m v X) (hm : m ≤ 2 ^ B) (j : ℕ) (hj : j < D) : ∀ L : TL, (∀ e ∈ L, okT N e.2 = true) → |gop N S L v j| ≤ (gW L * S.length * m : ℕ)
  | [], _ => by rw [gop_nil, abs_zero]; exact Int.natCast_nonneg _
  | (c, t) :: L, k => by
    have ih := g_bd h hm j hj L fun e he => k e (List.mem_cons_of_mem _ he)
    have p := t_bd hN hS (k _ List.mem_cons_self) h hm j hj
    have w : ((gW ((c, t) :: L) : ℕ) : ℤ) = |c| * mw t.M + gW L := by change ((c.natAbs * mw t.M + gW L : ℕ) : ℤ) = _; push_cast; rw [Int.abs_eq_natAbs]
    rw [gop_cons]; push_cast at p ih ⊢; rw [w]
    calc _ ≤ |c * sumV N (S.map fun s => (s.1, t.M)) v j| + |gop N S L v j| := abs_add_le _ _
      _ ≤ |c| * (S.length * mw t.M * m) + gW L * S.length * m := by rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left p (abs_nonneg _)) ih
      _ = _ := by ring

/-- **The packed evaluation.** -/
theorem gap_rep {m m' X : ℕ} {v : ℕ → ℤ} (h : Rep W D (2 ^ B) m v X) (hm : m ≤ 2 ^ B) (L : TL) (k : ∀ e ∈ L, okT N e.2 = true) (hw : gW L * S.length * m ≤ m') (hm' : m' ≤ 2 ^ B) :
    Rep W D (2 ^ B) m' (gop N S L v) (gap N S (zr D) L X) := by
  have bd : ∀ j < D, |gop N S L v j| ≤ m' := fun j hj => (g_bd hN hS h hm j hj L k).trans (by exact_mod_cast hw)
  refine ⟨bd, ?_⟩
  have u := gUL hN hS h hm L k
  have r : ((zr D : ℕ) : ℤ) = ∑ j ∈ range D, ((2 ^ B : ℕ) : ℤ) * 2 ^ (W * j) := by rw [zr_dig]; push_cast; rfl
  have t : (zr D : ℤ) + gU N S (zr D) X L - gL N S (zr D) X L = ∑ j ∈ range D, (gop N S L v j + (2 ^ B : ℕ)) * 2 ^ (W * j) := by
    rw [add_sub_assoc, u, r, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have p : 0 ≤ ∑ j ∈ range D, (gop N S L v j + (2 ^ B : ℕ)) * (2 : ℤ) ^ (W * j) := sum_nonneg fun j hj => by
    have := (abs_le.mp (bd j (mem_range.mp hj))).1
    have : (m' : ℤ) ≤ (2 ^ B : ℕ) := by exact_mod_cast hm'
    exact mul_nonneg (by linarith) (by positivity)
  rw [← t] at p ⊢
  change ((zr D + gU N S (zr D) X L - gL N S (zr D) X L : ℕ) : ℤ) = _
  rw [Nat.cast_sub (by have : ((gL N S (zr D) X L : ℕ) : ℤ) ≤ (zr D + gU N S (zr D) X L : ℕ) := by push_cast at p ⊢; linarith
                       exact_mod_cast this)]
  push_cast; ring
end Proofs

/-! ### Another base for four digits -/
/-- `n` pieces of `s` digits, each rewritten by `g`, at stride `s'`. -/
def spr (g : ℕ → ℕ) (s s' X : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (spr g s s' X n) (Nat.shiftLeft (g (Nat.mod (Nat.shiftRight X (Nat.mul W (Nat.mul n s))) (Nat.shiftLeft 1 (Nat.mul W s)))) (Nat.mul W (Nat.mul n s')))
/-- `m` further digits of value zero after `n s'` digits. -/
def fil (n' n s' X : ℕ) : ℕ := Nat.add X (Nat.shiftLeft (Nat.mul (2 ^ B) (rp W (Nat.mul (Nat.sub n' n) s'))) (Nat.mul W (Nat.mul n s')))

/-- The array in the new base: value at `q s' + r`. -/
def spv (n s s' : ℕ) (f : (ℕ → ℤ) → ℕ → ℤ) (v : ℕ → ℤ) (j : ℕ) : ℤ := if j / s' < n then f (fun r => v (j / s' * s + r)) (j % s') else 0

theorem piece {s n m X : ℕ} {v : ℕ → ℤ} (h : Rep W (n * s) (2 ^ B) m v X) (hm : m ≤ 2 ^ B) {q : ℕ} (hq : q < n) :
    Rep W s (2 ^ B) m (fun r => v (q * s + r)) (Nat.mod (Nat.shiftRight X (Nat.mul W (Nat.mul q s))) (Nat.shiftLeft 1 (Nat.mul W s))) := by
  have lt {r : ℕ} (hr : r < s) : q * s + r < n * s := by nlinarith [Nat.mul_le_mul_right s (Nat.succ_le_of_lt hq)]
  have b : ∀ r < s, |v (q * s + r)| ≤ m := fun r hr => h.bd _ (lt hr)
  refine ⟨b, ?_⟩
  have e := rep_nat h hm
  have hd := dg_lt par h.bd hm
  have hd' := dg_lt par b hm
  have key : (X >>> (W * (q * s))) % (1 <<< (W * s)) = ∑ j ∈ range s, dg s (2 ^ B) (fun r => v (q * s + r)) j * 2 ^ (W * j) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, e, tb par.pos hd, tb par.pos hd']
    have a1 : (W * (q * s) + i) / W = q * s + i / W := Nat.mul_add_div par.pos _ _
    have a2 : (W * (q * s) + i) % W = i % W := Nat.mul_add_mod _ _ _
    rw [a1, a2]
    by_cases hi : i / W < s
    · have l : i < W * s := by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul par.pos).mp hi
      have d : dg (n * s) (2 ^ B) v (q * s + i / W) = dg s (2 ^ B) (fun r => v (q * s + r)) (i / W) := by unfold dg; rw [ite_eq_left (lt hi), ite_eq_left hi]
      rw [d]; simp [l, hi, lt hi]
    · have l : ¬ i < W * s := fun l => hi ((Nat.div_lt_iff_lt_mul par.pos).mpr (by rw [mul_comm]; exact l))
      simp [l, hi]
  change (((X >>> (W * (q * s))) % (1 <<< (W * s)) : ℕ) : ℤ) = _
  rw [key]; push_cast
  exact sum_congr rfl fun j hj => by rw [dg_cast b hm (mem_range.mp hj)]; push_cast; ring

theorem blocks_sum {s' : ℕ} (hs : 0 < s') (F : ℕ → ℤ) : ∀ n, ∑ j ∈ range (n * s'), F j = ∑ q ∈ range n, ∑ r ∈ range s', F (q * s' + r)
  | 0 => by simp
  | n + 1 => by rw [Nat.succ_mul, sum_range_add, blocks_sum hs F n, sum_range_succ]

theorem spr_rep {g : ℕ → ℕ} {f : (ℕ → ℤ) → ℕ → ℤ} {n s s' m X : ℕ} {v : ℕ → ℤ} (hs : 0 < s') (hm : m ≤ 2 ^ B) (h : Rep W (n * s) (2 ^ B) m v X)
    (hg : ∀ (u : ℕ → ℤ) (Y : ℕ), Rep W s (2 ^ B) m u Y → Rep W s' (2 ^ B) m (f u) (g Y)) : Rep W (n * s') (2 ^ B) m (spv n s s' f v) (spr g s s' X n) := by
  have dv {q r : ℕ} (hr : r < s') : (q * s' + r) / s' = q ∧ (q * s' + r) % s' = r :=
    ⟨by rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hr, add_zero], by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  have p (q) (hq : q < n) := hg _ _ (piece h hm hq)
  have e : ∀ n' ≤ n, ((spr g s s' X n' : ℕ) : ℤ) = ∑ q ∈ range n', ∑ r ∈ range s', (spv n s s' f v (q * s' + r) + (2 ^ B : ℕ)) * 2 ^ (W * (q * s' + r)) := by
    intro n'
    induction n' with
    | zero => intro _; simp [spr]
    | succ n' ih =>
      intro hn
      rw [sum_range_succ, ← ih (by omega)]
      change ((spr g s s' X n' + (g _ <<< (W * (n' * s'))) : ℕ) : ℤ) = _
      rw [Nat.shiftLeft_eq]; push_cast
      refine congrArg _ ?_
      rw [(p n' (by omega)).eq, sum_mul]
      refine sum_congr rfl fun r hr => ?_
      obtain ⟨a, b⟩ := dv (q := n') (mem_range.mp hr)
      have : spv n s s' f v (n' * s' + r) = f (fun r => v (n' * s + r)) r := by unfold spv; rw [a, b, ite_eq_left (by omega)]
      rw [this, mul_add, pow_add]; push_cast; ring
  refine ⟨fun j hj => ?_, by rw [e n le_rfl, blocks_sum hs]⟩
  have hq : j / s' < n := (Nat.div_lt_iff_lt_mul hs).mpr hj
  unfold spv; rw [ite_eq_left hq]
  exact (p _ hq).bd _ (Nat.mod_lt _ hs)

theorem fil_rep {n n' s' m X : ℕ} {u : ℕ → ℤ} (hs : 0 < s') (hn : n ≤ n') (h : Rep W (n * s') (2 ^ B) m u X) (z : ∀ j, n * s' ≤ j → j < n' * s' → u j = 0) :
    Rep W (n' * s') (2 ^ B) m u (fil n' n s' X) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨fun j hj => ?_, ?_⟩
  · by_cases c : j < n * s'
    · exact h.bd j c
    · rw [z j (not_lt.mp c) hj, abs_zero]; exact Int.natCast_nonneg _
  · unfold fil
    change ((X + ((2 ^ B * rp W ((n + d - n) * s')) <<< (W * (n * s'))) : ℕ) : ℤ) = _
    rw [Nat.add_sub_cancel_left, Nat.shiftLeft_eq, add_mul n d s', sum_range_add, ← h.eq, rp_eq par.pos]
    push_cast
    refine congrArg _ ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [z (n * s' + j) (by omega) (by rw [add_mul]; have := mem_range.mp hj; omega), zero_add, mul_add, pow_add]; ring

#print axioms gap_rep
#print axioms spr_rep
#print axioms fil_rep
end FCP.PackOps
