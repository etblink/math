import Mathlib

/-! LOCAL CANDIDATE, not qualified. Integer arrays as one natural number, with local operators by masks and shifts.

An array `v 0, …, v (D-1)` with `|v j| ≤ m ≤ β`, `2β < 2^W`, is stored as `X = Σ_j (v j + β) 2^(W j)` (`Rep`). Positions are
read in base `N`; `lv M s v` applies a small `N × N` integer matrix `M` to the digit of stride `s`. `lvN` computes it with
shifts and one mask, `N` selections for the whole array (`lev_rep`). `lc_rep`: linear combinations. `rep_inj`: equal numbers
are equal arrays. Nothing is evaluated here. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace FCP.DigitArrays
open Finset

/-- Digits read from bits. -/
theorem dig_lt {W : ℕ} {d : ℕ → ℕ} (hd : ∀ j, d j < 2 ^ W) (D : ℕ) : ∑ j ∈ range D, d j * 2 ^ (W * j) < 2 ^ (W * D) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ, Nat.mul_succ, pow_add]
    have := hd D
    have h : (d D + 1) * 2 ^ (W * D) ≤ 2 ^ W * 2 ^ (W * D) := Nat.mul_le_mul_right _ this
    calc _ < 2 ^ (W * D) + d D * 2 ^ (W * D) := by omega
      _ = (d D + 1) * 2 ^ (W * D) := by ring
      _ ≤ _ := by rw [mul_comm (2 ^ (W * D))]; exact h

theorem tb {W : ℕ} (hW : 0 < W) {d : ℕ → ℕ} (hd : ∀ j, d j < 2 ^ W) (D i : ℕ) :
    (∑ j ∈ range D, d j * 2 ^ (W * j)).testBit i = (decide (i / W < D) && (d (i / W)).testBit (i % W)) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ, add_comm, mul_comm (d D), Nat.testBit_two_pow_mul_add _ (dig_lt hd D), ih]
    have e := Nat.div_add_mod i W
    have l := Nat.mod_lt i hW
    by_cases h : i < W * D
    · rw [ite_eq_left h]
      have : i / W < D := Nat.div_lt_of_lt_mul h
      simp [this, Nat.lt_succ_of_lt this]
    · rw [ite_eq_right h]
      have hD : D ≤ i / W := (Nat.le_div_iff_mul_le hW).mpr (by rw [mul_comm]; omega)
      by_cases h' : i / W = D
      · have : i - W * D = i % W := by rw [h'] at e; omega
        rw [this, h']; simp
      · have h2 : D < i / W := lt_of_le_of_ne hD (Ne.symm h')
        have : (d D).testBit (i - W * D) = false := by
          refine Nat.testBit_lt_two_pow ((hd D).trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
          have : W * (D + 1) ≤ W * (i / W) := Nat.mul_le_mul_left _ h2
          rw [Nat.mul_succ] at this; omega
        rw [this]; simp [Nat.not_lt.mpr h2]

/-- **Selection**: shift by `t` positions, then a mask of whole digits. -/
theorem sel {W : ℕ} (hW : 0 < W) {d : ℕ → ℕ} (hd : ∀ j, d j < 2 ^ W) (D t : ℕ) (S : ℕ → Prop) [DecidablePred S] (hS : ∀ j < D, S j → j + t < D) :
    Nat.land (Nat.shiftRight (∑ j ∈ range D, d j * 2 ^ (W * j)) (W * t)) (∑ j ∈ range D, (if S j then 2 ^ W - 1 else 0) * 2 ^ (W * j)) =
      ∑ j ∈ range D, (if S j then d (j + t) else 0) * 2 ^ (W * j) := by
  have hm : ∀ j, (if S j then 2 ^ W - 1 else 0) < 2 ^ W := fun j => by
    have := Nat.two_pow_pos W; split_ifs <;> omega
  have hr : ∀ j, (if S j then d (j + t) else 0) < 2 ^ W := fun j => by
    split_ifs
    · exact hd _
    · exact Nat.two_pow_pos W
  apply Nat.eq_of_testBit_eq
  intro i
  change ((∑ j ∈ range D, d j * 2 ^ (W * j)) >>> (W * t) &&& _).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, tb hW hd, tb hW hm, tb hW hr, Nat.mul_add_div hW, Nat.mul_add_mod]
  by_cases h : i / W < D
  · by_cases s : S (i / W)
    · have := hS _ h s
      have q : (2 ^ W - 1).testBit (i % W) = true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (Nat.mod_lt i hW)
      rw [add_comm t]; simp [h, s, this, q]
    · simp [s]
  · simp [h]

/-! ### Arrays -/

/-- `X` stores `v` with offset `β`; the values are bounded by `m`. -/
structure Rep (W D β m : ℕ) (v : ℕ → ℤ) (X : ℕ) : Prop where
  bd : ∀ j < D, |v j| ≤ m
  eq : (X : ℤ) = ∑ j ∈ range D, (v j + β) * 2 ^ (W * j)

/-- Admissible parameters. -/
structure Par (W β : ℕ) : Prop where
  pos : 0 < W
  lt : 2 * β < 2 ^ W

/-- The digits of a stored array. -/
def dg (D β : ℕ) (v : ℕ → ℤ) (j : ℕ) : ℕ := if j < D then (v j + β).toNat else 0
theorem dg_cast {D β m : ℕ} {v : ℕ → ℤ} (h : ∀ j < D, |v j| ≤ m) (hm : m ≤ β) {j : ℕ} (hj : j < D) : (dg D β v j : ℤ) = v j + β := by
  unfold dg; rw [ite_eq_left hj]
  have := (abs_le.mp (h j hj)).1
  exact Int.toNat_of_nonneg (by have : (m : ℤ) ≤ β := by exact_mod_cast hm
                                linarith)
theorem dg_lt {W D β m : ℕ} (P : Par W β) {v : ℕ → ℤ} (h : ∀ j < D, |v j| ≤ m) (hm : m ≤ β) (j : ℕ) : dg D β v j < 2 ^ W := by
  by_cases hj : j < D
  · have e := dg_cast h hm hj
    have := (abs_le.mp (h j hj)).2
    have h1 : (m : ℤ) ≤ β := by exact_mod_cast hm
    have h2 : (2 * β : ℤ) < 2 ^ W := by exact_mod_cast P.lt
    have : (dg D β v j : ℤ) < 2 ^ W := by rw [e]; linarith
    exact_mod_cast this
  · unfold dg; rw [ite_eq_right hj]; exact Nat.two_pow_pos W
theorem rep_nat {W D β m : ℕ} {v : ℕ → ℤ} {X : ℕ} (h : Rep W D β m v X) (hm : m ≤ β) : X = ∑ j ∈ range D, dg D β v j * 2 ^ (W * j) := by
  have : (X : ℤ) = ((∑ j ∈ range D, dg D β v j * 2 ^ (W * j) : ℕ) : ℤ) := by
    rw [h.eq]; push_cast
    exact sum_congr rfl fun j hj => by rw [dg_cast h.bd hm (mem_range.mp hj)]
  exact_mod_cast this
theorem rep_congr {W D β m : ℕ} {v v' : ℕ → ℤ} {X : ℕ} (h : Rep W D β m v X) (e : ∀ j < D, v' j = v j) : Rep W D β m v' X :=
  ⟨fun j hj => by rw [e j hj]; exact h.bd j hj, by rw [h.eq]; exact sum_congr rfl fun j hj => by rw [e j (mem_range.mp hj)]⟩
theorem rep_mono {W D β m m' : ℕ} {v : ℕ → ℤ} {X : ℕ} (h : Rep W D β m v X) (e : m ≤ m') : Rep W D β m' v X :=
  ⟨fun j hj => (h.bd j hj).trans (by exact_mod_cast e), h.eq⟩

/-- **Equal numbers are equal arrays.** -/
theorem rep_inj {W D β m m' : ℕ} (P : Par W β) (hm : m ≤ β) (hm' : m' ≤ β) {v v' : ℕ → ℤ} {X : ℕ} (h : Rep W D β m v X) (h' : Rep W D β m' v' X) {j : ℕ} (hj : j < D) : v j = v' j := by
  have e := (rep_nat h hm).symm.trans (rep_nat h' hm')
  have b : dg D β v j = dg D β v' j := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < W
    · have k := congrArg (fun n => Nat.testBit n (W * j + i)) e
      rw [tb P.pos (dg_lt P h.bd hm), tb P.pos (dg_lt P h'.bd hm'), Nat.mul_add_div P.pos, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi] at k
      simpa [hj] using k
    · have hi := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.not_lt.mp hi)
      rw [Nat.testBit_lt_two_pow ((dg_lt P h.bd hm j).trans_le hi), Nat.testBit_lt_two_pow ((dg_lt P h'.bd hm' j).trans_le hi)]
  have k := congrArg (Nat.cast (R := ℤ)) b
  rw [dg_cast h.bd hm hj, dg_cast h'.bd hm' hj] at k
  linarith

/-! ### The number `Σ 2^(W j)` and the masks -/

theorem geom (W n s : ℕ) (hW : 0 < W * s) : (2 ^ (W * (n * s)) - 1) / (2 ^ (W * s) - 1) = ∑ q ∈ range n, 2 ^ (W * (q * s)) := by
  have h : 1 < 2 ^ (W * s) := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hW)
  have g := Nat.geomSum_eq (m := 2 ^ (W * s)) h n
  have e (q : ℕ) : 2 ^ (W * (q * s)) = (2 ^ (W * s)) ^ q := by rw [← pow_mul]; ring_nf
  simp only [e]; exact g.symm

/-- `2^n` by a shift; the kernel accepts no exponent above `2^24` in `Nat.pow`. -/
def p2 (n : ℕ) : ℕ := Nat.shiftLeft 1 n
theorem p2_eq (n : ℕ) : p2 n = 2 ^ n := by change 1 <<< n = _; rw [Nat.shiftLeft_eq, one_mul]
/-- Repunit. -/
def rp (W D : ℕ) : ℕ := Nat.div (Nat.sub (p2 (Nat.mul W D)) 1) (Nat.sub (Nat.pow 2 W) 1)
theorem rp_eq {W : ℕ} (hW : 0 < W) (D : ℕ) : rp W D = ∑ j ∈ range D, 2 ^ (W * j) := by
  have := geom W D 1 (by omega)
  simp only [mul_one] at this
  unfold rp; rw [p2_eq]; exact this

/-- `Σ 2^(W j)` over the positions `j = lo + s N hi`, `lo < s`. -/
def mb (W D N s : ℕ) : ℕ := Nat.div (rp W D) (Nat.div (Nat.sub (p2 (Nat.mul W (Nat.mul N s))) 1) (Nat.sub (p2 (Nat.mul W s)) 1))

/-- Splitting a range by the digit of stride `s`. -/
theorem split (N s h : ℕ) (hN : 0 < N) (hs : 0 < s) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ range (s * N * h), f j = ∑ j ∈ range (s * N * h) with j / s % N = 0, ∑ r ∈ range N, f (j + r * s) := by
  rw [← sum_fiberwise_of_maps_to (s := range (s * N * h)) (t := (range (s * N * h)).filter fun j => j / s % N = 0) (g := fun j => j - j / s % N * s)]
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj, hz⟩ := mem_filter.mp hj
    have hj := mem_range.mp hj
    symm
    refine sum_bij (fun r _ => j + r * s) (fun r hr => ?_) (fun r _ r' _ e => ?_) (fun i hi => ?_) (fun _ _ => rfl)
    · have hr := mem_range.mp hr
      have q : (j + r * s) / s = j / s + r := Nat.add_mul_div_right _ _ hs
      have q2 : (j / s + r) % N = r := by rw [Nat.add_mod, hz, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      refine mem_filter.mpr ⟨mem_range.mpr ?_, by rw [q, q2]; omega⟩
      have a : j / s < N * h := by
        rw [Nat.div_lt_iff_lt_mul hs]; calc j < s * N * h := hj
          _ = N * h * s := by ring
      have b : j / s + r < N * h := by
        obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hz
        rw [hc] at a ⊢
        have : c < h := Nat.lt_of_mul_lt_mul_left a
        calc N * c + r < N * c + N := by omega
          _ = N * (c + 1) := by ring
          _ ≤ N * h := Nat.mul_le_mul_left _ this
      have c := (Nat.div_lt_iff_lt_mul hs).mp (by rw [q]; exact b : (j + r * s) / s < N * h)
      calc _ < N * h * s := c
        _ = _ := by ring
    · exact Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel e)
    · obtain ⟨hi, e⟩ := mem_filter.mp hi
      refine ⟨i / s % N, mem_range.mpr (Nat.mod_lt _ hN), ?_⟩
      have : i / s % N * s ≤ i := (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)
      omega
  · intro j hj
    have hj := mem_range.mp hj
    have l : j / s % N * s ≤ j := (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    have : (j - j / s % N * s) / s = j / s - j / s % N := by rw [mul_comm, Nat.sub_mul_div]
    rw [this]
    exact (Nat.dvd_iff_mod_eq_zero).mp (Nat.dvd_sub_mod _)

theorem mb_eq {W N s h : ℕ} (hW : 0 < W) (hN : 0 < N) (hs : 0 < s) : mb W (s * N * h) N s = ∑ j ∈ range (s * N * h), (if j / s % N = 0 then 1 else 0) * 2 ^ (W * j) := by
  unfold mb; rw [p2_eq, p2_eq]
  have g := geom W N s (by positivity)
  change rp W _ / ((2 ^ (W * (N * s)) - 1) / (2 ^ (W * s) - 1)) = _
  rw [g, rp_eq hW, split N s h hN hs]
  have : ∑ j ∈ range (s * N * h) with j / s % N = 0, ∑ r ∈ range N, 2 ^ (W * (j + r * s)) = (∑ q ∈ range N, 2 ^ (W * (q * s))) * ∑ j ∈ range (s * N * h), (if j / s % N = 0 then 1 else 0) * 2 ^ (W * j) := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun r _ => ?_
    rw [mul_add, pow_add, mul_comm]
  rw [this]
  refine Nat.mul_div_cancel_left _ (sum_pos (fun _ _ => Nat.two_pow_pos _) ⟨0, mem_range.mpr hN⟩)

/-- The mask of the positions with digit zero. -/
def full (W m : ℕ) : ℕ := Nat.sub (Nat.shiftLeft m W) m
theorem full_eq {W N s h : ℕ} (hW : 0 < W) (hN : 0 < N) (hs : 0 < s) :
    full W (mb W (s * N * h) N s) = ∑ j ∈ range (s * N * h), (if j / s % N = 0 then 2 ^ W - 1 else 0) * 2 ^ (W * j) := by
  unfold full; rw [mb_eq hW hN hs]
  change _ <<< W - _ = _
  rw [Nat.shiftLeft_eq]
  have := Nat.two_pow_pos W
  apply Nat.sub_eq_of_eq_add
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [one_mul, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel this, mul_comm]
  · simp

/-! ### One level -/

abbrev Mat := List (List (ℕ × ℤ))
/-- A row applied to the values along one digit. -/
def rowV (row : List (ℕ × ℤ)) (x : ℕ → ℤ) : ℤ := (row.map fun e => e.2 * x e.1).sum
/-- `M` applied to the digit of stride `s`. -/
def lv (M : Mat) (N s : ℕ) (v : ℕ → ℤ) (j : ℕ) : ℤ := rowV (M.getD (j / s % N) []) fun q => v (j - j / s % N * s + q * s)

/-- Selected digits `q`, moved to digit zero. -/
def Y (W s F X q : ℕ) : ℕ := Nat.land (Nat.shiftRight X (Nat.mul W (Nat.mul q s))) F
def mul1 (n y : ℕ) : ℕ := match n with
  | 1 => y
  | n => Nat.mul n y
theorem mul1_eq (n y : ℕ) : mul1 n y = n * y := by
  unfold mul1; split
  · rw [one_mul]
  · rfl
def rowN (W s F X Xc : ℕ) : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (q, .ofNat n) :: r => Nat.add (mul1 n (Y W s F X q)) (rowN W s F X Xc r)
  | (q, .negSucc n) :: r => Nat.add (mul1 (Nat.succ n) (Y W s F Xc q)) (rowN W s F X Xc r)
/-- Sum of the absolute values of a row. -/
def wt : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (_, c) :: r => Nat.add c.natAbs (wt r)
def levN (W s F X Xc : ℕ) : Mat → ℕ → ℕ
  | [], _ => 0
  | row :: M, r => Nat.add (Nat.shiftLeft (rowN W s F X Xc row) (Nat.mul W (Nat.mul r s))) (levN W s F X Xc M (Nat.succ r))
def cntN (W s m : ℕ) : Mat → ℕ → ℕ
  | [], _ => 0
  | row :: M, r => Nat.add (Nat.shiftLeft (Nat.mul (wt row) m) (Nat.mul W (Nat.mul r s))) (cntN W s m M (Nat.succ r))

/-- Levels to be summed: stride and matrix. -/
def sumN (W D N X Xc : ℕ) : List (ℕ × Mat) → ℕ
  | [] => 0
  | (s, M) :: L => Nat.add (levN W s (full W (mb W D N s)) X Xc M 0) (sumN W D N X Xc L)
def sumC (W D N : ℕ) : List (ℕ × Mat) → ℕ
  | [] => 0
  | (s, M) :: L => Nat.add (cntN W s (mb W D N s) M 0) (sumC W D N L)
def sumV (N : ℕ) (L : List (ℕ × Mat)) (v : ℕ → ℤ) (j : ℕ) : ℤ := (L.map fun e => lv e.2 N e.1 v j).sum
/-- The stored result. -/
def opN (W D N β : ℕ) (L : List (ℕ × Mat)) (X : ℕ) : ℕ :=
  Nat.sub (Nat.add (sumN W D N X (Nat.sub (Nat.mul (Nat.mul 2 β) (rp W D)) X) L) (Nat.mul β (rp W D))) (Nat.mul β (sumC W D N L))

def mw (M : Mat) : ℕ := (M.map wt).foldr max 0
def wtL (L : List (ℕ × Mat)) : ℕ := (L.map fun e => mw e.2).sum
/-- Shape of a level list for `D` positions. -/
def okL (D N : ℕ) (L : List (ℕ × Mat)) : Prop := ∀ e ∈ L, 0 < e.1 ∧ (∃ h, D = e.1 * N * h) ∧ e.2.length = N ∧ ∀ row ∈ e.2, ∀ q ∈ row, q.1 < N

section Proofs
variable {W D N β m : ℕ} (P : Par W β) (hN : 0 < N)

theorem rep_neg {v : ℕ → ℤ} {X : ℕ} (h : Rep W D β m v X) (hW : 0 < W) (hm : m ≤ β) : Rep W D β m (fun j => -v j) (Nat.sub (Nat.mul (Nat.mul 2 β) (rp W D)) X) := by
  refine ⟨fun j hj => by rw [abs_neg]; exact h.bd j hj, ?_⟩
  have e : ((2 * β * rp W D : ℕ) : ℤ) - X = ∑ j ∈ range D, (-v j + β) * 2 ^ (W * j) := by
    rw [rp_eq hW, h.eq]; push_cast; rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have p : 0 ≤ ∑ j ∈ range D, (-v j + β) * (2 : ℤ) ^ (W * j) := sum_nonneg fun j hj => by
    have := (abs_le.mp (h.bd j (mem_range.mp hj))).2
    have : (m : ℤ) ≤ β := by exact_mod_cast hm
    exact mul_nonneg (by linarith) (by positivity)
  change ((2 * β * rp W D - X : ℕ) : ℤ) = _
  rw [← e] at p ⊢
  exact Nat.cast_sub (by have : (X : ℤ) ≤ (2 * β * rp W D : ℕ) := by linarith
                         exact_mod_cast this)

include P hN in
theorem Y_eq {v : ℕ → ℤ} {X s h : ℕ} (hX : Rep W (s * N * h) β m v X) (hm : m ≤ β) (hs : 0 < s) {q : ℕ} (hq : q < N) :
    (Y W s (full W (mb W (s * N * h) N s)) X q : ℤ) = ∑ j ∈ range (s * N * h) with j / s % N = 0, (v (j + q * s) + β) * 2 ^ (W * j) := by
  have b : ∀ j < s * N * h, j / s % N = 0 → j + q * s < s * N * h := fun j hj hz => by
    have := split N s h hN hs (fun i => if i < s * N * h then 0 else 1)
    rw [sum_eq_zero fun i hi => ite_eq_left (mem_range.mp hi)] at this
    have k := (sum_eq_zero_iff.mp this.symm) j (mem_filter.mpr ⟨mem_range.mpr hj, hz⟩)
    have k2 := (sum_eq_zero_iff.mp k) q (mem_range.mpr hq)
    by_contra c
    rw [ite_eq_right c] at k2; exact absurd k2 one_ne_zero
  unfold Y
  rw [full_eq P.pos hN hs]
  have e := rep_nat hX hm
  have k := sel P.pos (dg_lt P hX.bd hm) (s * N * h) (q * s) (fun j => j / s % N = 0) b
  rw [← e] at k
  change ((Nat.land (Nat.shiftRight X (W * (q * s))) _ : ℕ) : ℤ) = _
  rw [k]; push_cast
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨hj, hz⟩ := mem_filter.mp hj
  rw [dg_cast hX.bd hm (b j (mem_range.mp hj) hz)]

include P hN in
theorem rowN_eq {v : ℕ → ℤ} {X s h : ℕ} (hX : Rep W (s * N * h) β m v X) (hm : m ≤ β) (hs : 0 < s) : ∀ (row : List (ℕ × ℤ)), (∀ q ∈ row, q.1 < N) →
    (rowN W s (full W (mb W (s * N * h) N s)) X (Nat.sub (Nat.mul (Nat.mul 2 β) (rp W (s * N * h))) X) row : ℤ) =
      ∑ j ∈ range (s * N * h) with j / s % N = 0, (rowV row (fun q => v (j + q * s)) + β * wt row) * 2 ^ (W * j)
  | [], _ => by unfold rowN rowV wt; simp
  | (q, .ofNat n) :: r, hr => by
    have ih := rowN_eq hX hm hs r fun e he => hr e (List.mem_cons_of_mem _ he)
    unfold rowN
    change ((mul1 n _ + rowN _ _ _ _ _ r : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, mul1_eq, Nat.cast_mul, Y_eq P hN hX hm hs (hr _ List.mem_cons_self), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have w : (wt ((q, Int.ofNat n) :: r) : ℤ) = n + wt r := by change ((n + wt r : ℕ) : ℤ) = _; push_cast; ring
    have t : rowV ((q, Int.ofNat n) :: r) (fun q => v (j + q * s)) = n * v (j + q * s) + rowV r (fun q => v (j + q * s)) := by unfold rowV; rw [List.map_cons, List.sum_cons]; rfl
    rw [w, t]; ring
  | (q, .negSucc n) :: r, hr => by
    have ih := rowN_eq hX hm hs r fun e he => hr e (List.mem_cons_of_mem _ he)
    unfold rowN
    change ((mul1 (n + 1) _ + rowN _ _ _ _ _ r : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, mul1_eq, Nat.cast_mul, Y_eq P hN (rep_neg hX P.pos hm) hm hs (hr _ List.mem_cons_self), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have w : (wt ((q, Int.negSucc n) :: r) : ℤ) = (n + 1) + wt r := by change ((n + 1 + wt r : ℕ) : ℤ) = _; push_cast; ring
    have t : rowV ((q, Int.negSucc n) :: r) (fun q => v (j + q * s)) = -(n + 1) * v (j + q * s) + rowV r (fun q => v (j + q * s)) := by
      unfold rowV; rw [List.map_cons, List.sum_cons, Int.negSucc_eq]
    rw [w, t]; push_cast; ring

theorem levN_eq {W s F X Xc : ℕ} : ∀ (M : Mat) (r : ℕ), levN W s F X Xc M r = ∑ i ∈ range M.length, rowN W s F X Xc (M.getD i []) * 2 ^ (W * ((r + i) * s))
  | [], _ => rfl
  | row :: M, r => by
    unfold levN
    rw [List.length_cons, sum_range_succ']
    change _ <<< (W * (r * s)) + levN _ _ _ _ _ M (r + 1) = _
    rw [levN_eq M (r + 1), Nat.shiftLeft_eq, add_comm]
    refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) rfl
    rw [List.getD_cons_succ, show r + 1 + i = r + (i + 1) by ring]
theorem cntN_eq {W s m : ℕ} : ∀ (M : Mat) (r : ℕ), cntN W s m M r = ∑ i ∈ range M.length, wt (M.getD i []) * m * 2 ^ (W * ((r + i) * s))
  | [], _ => rfl
  | row :: M, r => by
    unfold cntN
    rw [List.length_cons, sum_range_succ']
    change _ <<< (W * (r * s)) + cntN _ _ _ M (r + 1) = _
    rw [cntN_eq M (r + 1), Nat.shiftLeft_eq, add_comm]
    refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) rfl
    rw [List.getD_cons_succ, show r + 1 + i = r + (i + 1) by ring]

/-- Digit arithmetic at a shifted position. -/
theorem dig_shift {N s j r : ℕ} (hs : 0 < s) (hr : r < N) (hz : j / s % N = 0) : (j + r * s) / s % N = r ∧ ∀ q, j + r * s - r * s + q * s = j + q * s :=
  ⟨by rw [Nat.add_mul_div_right _ _ hs, Nat.add_mod, hz, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr], fun q => by omega⟩

include P hN in
theorem lev_eq {v : ℕ → ℤ} {X s h : ℕ} (hX : Rep W (s * N * h) β m v X) (hm : m ≤ β) (hs : 0 < s) {M : Mat} (hl : M.length = N) (hM : ∀ row ∈ M, ∀ q ∈ row, q.1 < N) :
    (levN W s (full W (mb W (s * N * h) N s)) X (Nat.sub (Nat.mul (Nat.mul 2 β) (rp W (s * N * h))) X) M 0 : ℤ) =
      ∑ j ∈ range (s * N * h), (lv M N s v j + β * wt (M.getD (j / s % N) [])) * 2 ^ (W * j) := by
  rw [levN_eq, split N s h hN hs, hl]; push_cast
  rw [sum_comm (s := (range (s * N * h)).filter _)]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.mp hr
  rw [rowN_eq P hN hX hm hs _ (hM _ (by rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hr)]; exact List.getElem_mem _)), sum_mul]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨a, b⟩ := dig_shift hs hr (mem_filter.mp hj).2
  unfold lv
  rw [a]; simp only [b]
  rw [zero_add, mul_add, pow_add]; ring

include P hN in
theorem cnt_eq {s h : ℕ} (hs : 0 < s) {M : Mat} (hl : M.length = N) :
    (cntN W s (mb W (s * N * h) N s) M 0 : ℤ) = ∑ j ∈ range (s * N * h), (wt (M.getD (j / s % N) []) : ℤ) * 2 ^ (W * j) := by
  rw [cntN_eq, split N s h hN hs, hl, mb_eq P.pos hN hs]; push_cast
  rw [sum_comm (s := (range (s * N * h)).filter _)]
  refine sum_congr rfl fun r hr => ?_
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, mul_sum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨a, -⟩ := dig_shift hs (mem_range.mp hr) (mem_filter.mp hj).2
  rw [a, zero_add, mul_add, pow_add]; ring

theorem rowV_bd {x : ℕ → ℤ} {m : ℕ} : ∀ row : List (ℕ × ℤ), (∀ q ∈ row, |x q.1| ≤ m) → |rowV row x| ≤ wt row * m
  | [], _ => by simp [rowV, wt]
  | (q, c) :: r, h => by
    have ih := rowV_bd r fun e he => h e (List.mem_cons_of_mem _ he)
    have h0 := h _ List.mem_cons_self
    have e : rowV ((q, c) :: r) x = c * x q + rowV r x := by unfold rowV; rw [List.map_cons, List.sum_cons]
    have w : (wt ((q, c) :: r) : ℤ) = |c| + wt r := by change ((c.natAbs + wt r : ℕ) : ℤ) = _; push_cast; rw [Int.abs_eq_natAbs]
    rw [e, w]
    calc _ ≤ |c * x q| + |rowV r x| := abs_add_le _ _
      _ ≤ |c| * m + wt r * m := by rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)) ih
      _ = _ := by ring
theorem wt_le_mw : ∀ (M : Mat) (i : ℕ), wt (M.getD i []) ≤ mw M
  | [], i => by simp [wt]
  | row :: M, 0 => le_max_left _ _
  | row :: M, i + 1 => (wt_le_mw M i).trans (le_max_right _ _)

include hN in
theorem lv_bd {v : ℕ → ℤ} {s h : ℕ} (hs : 0 < s) (hv : ∀ j < s * N * h, |v j| ≤ m) {M : Mat} (hM : ∀ row ∈ M, ∀ q ∈ row, q.1 < N) {j : ℕ} (hj : j < s * N * h) :
    |lv M N s v j| ≤ mw M * m := by
  have a := rowV_bd (x := fun q => v (j - j / s % N * s + q * s)) (m := m) (M.getD (j / s % N) []) fun q hq => by
    by_cases hl : j / s % N < M.length
    · rw [List.getD_eq_getElem _ _ hl] at hq
      have hq' := hM _ (List.getElem_mem hl) q hq
      apply hv
      have e : j - j / s % N * s + q.1 * s = j % s + s * (q.1 + N * (j / s / N)) := by
        have e1 := Nat.div_add_mod j s
        have e2 := Nat.div_add_mod (j / s) N
        have : j / s % N * s ≤ j := (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)
        zify [this]; 
        have e1' : (s : ℤ) * (j / s : ℕ) + (j % s : ℕ) = j := by exact_mod_cast e1
        have e2' : (N : ℤ) * (j / s / N : ℕ) + (j / s % N : ℕ) = (j / s : ℕ) := by exact_mod_cast e2
        push_cast at e1' e2' ⊢
        linear_combination (-1 : ℤ) * e1' - s * e2'
      rw [e]
      have h1 := Nat.mod_lt j hs
      have h2 : j / s / N < h := by
        rw [Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul hj
      calc _ < s + s * (q.1 + N * (j / s / N)) := by omega
        _ = s * (q.1 + 1 + N * (j / s / N)) := by ring
        _ ≤ s * (N * (j / s / N + 1)) := Nat.mul_le_mul_left _ (by rw [Nat.mul_succ]; omega)
        _ ≤ s * (N * h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        _ = _ := by ring
    · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hl)] at hq; exact absurd hq List.not_mem_nil
  refine a.trans ?_
  have : (wt (M.getD (j / s % N) []) : ℤ) ≤ mw M := by exact_mod_cast wt_le_mw M _
  exact mul_le_mul_of_nonneg_right this (by positivity)

include P hN in
theorem sum_eq {v : ℕ → ℤ} {X : ℕ} (hX : Rep W D β m v X) (hm : m ≤ β) : ∀ L : List (ℕ × Mat), okL D N L →
    (sumN W D N X (Nat.sub (Nat.mul (Nat.mul 2 β) (rp W D)) X) L : ℤ) - β * sumC W D N L = ∑ j ∈ range D, sumV N L v j * 2 ^ (W * j) ∧ ∀ j < D, |sumV N L v j| ≤ wtL L * m
  | [], _ => by simp [sumN, sumC, sumV, wtL]
  | (s, M) :: L, h => by
    obtain ⟨ih, ib⟩ := sum_eq hX hm L fun e he => h e (List.mem_cons_of_mem _ he)
    obtain ⟨hs, ⟨g, rfl⟩, hl, hM⟩ := h _ List.mem_cons_self
    dsimp only at hs hl hM
    have a := lev_eq P hN hX hm hs hl hM
    have c := cnt_eq (h := g) P hN hs hl
    have e (j) : sumV N ((s, M) :: L) v j = lv M N s v j + sumV N L v j := by unfold sumV; rw [List.map_cons, List.sum_cons]
    constructor
    · unfold sumN sumC
      change ((levN _ _ _ _ _ M 0 + sumN _ _ _ _ _ L : ℕ) : ℤ) - β * ((cntN _ _ _ M 0 + sumC _ _ _ L : ℕ) : ℤ) = _
      rw [Nat.cast_add, Nat.cast_add, a, c]
      have : ∑ j ∈ range (s * N * g), sumV N ((s, M) :: L) v j * 2 ^ (W * j) = ∑ j ∈ range (s * N * g), (lv M N s v j + β * wt (M.getD (j / s % N) [])) * 2 ^ (W * j) -
          β * ∑ j ∈ range (s * N * g), (wt (M.getD (j / s % N) []) : ℤ) * 2 ^ (W * j) + ∑ j ∈ range (s * N * g), sumV N L v j * 2 ^ (W * j) := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by rw [e]; ring
      rw [this, ← ih]; ring
    · intro j hj
      have : (wtL ((s, M) :: L) : ℤ) = mw M + wtL L := by unfold wtL; rw [List.map_cons, List.sum_cons]; push_cast; ring
      rw [e, this, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (lv_bd hN hs hX.bd hM hj) (ib j hj))

include P hN in
/-- **One operator application.** -/
theorem op_rep {v : ℕ → ℤ} {X m' : ℕ} (hX : Rep W D β m v X) (hm : m ≤ β) {L : List (ℕ × Mat)} (hL : okL D N L) (hb : wtL L * m ≤ m') (hm' : m' ≤ β) :
    Rep W D β m' (sumV N L v) (opN W D N β L X) := by
  obtain ⟨e, b⟩ := sum_eq P hN hX hm L hL
  have b' : ∀ j < D, |sumV N L v j| ≤ m' := fun j hj => (b j hj).trans (by exact_mod_cast hb)
  refine ⟨b', ?_⟩
  have r : ((rp W D : ℕ) : ℤ) = ∑ j ∈ range D, 2 ^ (W * j) := by rw [rp_eq P.pos]; push_cast; rfl
  have t : (sumN W D N X (Nat.sub (Nat.mul (Nat.mul 2 β) (rp W D)) X) L : ℤ) + β * rp W D - β * sumC W D N L = ∑ j ∈ range D, (sumV N L v j + β) * 2 ^ (W * j) := by
    have : ∑ j ∈ range D, (sumV N L v j + β) * (2 : ℤ) ^ (W * j) = ∑ j ∈ range D, sumV N L v j * 2 ^ (W * j) + β * rp W D := by
      rw [r, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this, ← e]; ring
  have p : 0 ≤ ∑ j ∈ range D, (sumV N L v j + β) * (2 : ℤ) ^ (W * j) := sum_nonneg fun j hj => by
    have := (abs_le.mp (b' j (mem_range.mp hj))).1
    have : (m' : ℤ) ≤ β := by exact_mod_cast hm'
    exact mul_nonneg (by linarith) (by positivity)
  rw [← t] at p ⊢
  unfold opN
  change ((sumN W D N X _ L + β * rp W D - β * sumC W D N L : ℕ) : ℤ) = _
  rw [Nat.cast_sub (by have : ((β * sumC W D N L : ℕ) : ℤ) ≤ (sumN W D N X (Nat.sub (Nat.mul (Nat.mul 2 β) (rp W D)) X) L + β * rp W D : ℕ) := by push_cast; linarith
                       exact_mod_cast this)]
  push_cast; ring
end Proofs

/-! ### Linear combinations -/
def lcV : List (ℤ × (ℕ → ℤ)) → ℕ → ℤ
  | [], _ => 0
  | (c, v) :: L, j => c * v j + lcV L j
/-- `Σ c X` with complements for negative `c`, and the sum of `|c|`. -/
def lcN (Z : ℕ) : List (ℤ × ℕ) → ℕ
  | [] => 0
  | (.ofNat n, X) :: L => Nat.add (mul1 n X) (lcN Z L)
  | (.negSucc n, X) :: L => Nat.add (mul1 (Nat.succ n) (Nat.sub Z X)) (lcN Z L)
def lcW : List (ℤ × ℕ) → ℕ
  | [] => 0
  | (c, _) :: L => Nat.add c.natAbs (lcW L)
def lcX (W D β : ℕ) (L : List (ℤ × ℕ)) : ℕ := Nat.sub (Nat.add (lcN (Nat.mul (Nat.mul 2 β) (rp W D)) L) (Nat.mul β (rp W D))) (Nat.mul (Nat.mul β (lcW L)) (rp W D))

inductive Reps (W D β m : ℕ) : List (ℤ × (ℕ → ℤ)) → List (ℤ × ℕ) → Prop
  | nil : Reps W D β m [] []
  | cons {c v X V L} : Rep W D β m v X → Reps W D β m V L → Reps W D β m ((c, v) :: V) ((c, X) :: L)

theorem lc_rep {W D β m m' : ℕ} (P : Par W β) (hm : m ≤ β) (hm' : m' ≤ β) {V : List (ℤ × (ℕ → ℤ))} {L : List (ℤ × ℕ)} (h : Reps W D β m V L) (hb : lcW L * m ≤ m') :
    Rep W D β m' (lcV V) (lcX W D β L) := by
  have r : ((rp W D : ℕ) : ℤ) = ∑ j ∈ range D, 2 ^ (W * j) := by rw [rp_eq P.pos]; push_cast; rfl
  have k : (lcN (Nat.mul (Nat.mul 2 β) (rp W D)) L : ℤ) = ∑ j ∈ range D, (lcV V j + β * lcW L) * 2 ^ (W * j) ∧ ∀ j < D, |lcV V j| ≤ lcW L * m := by
    clear hb
    induction h with
    | nil => simp [lcN, lcV, lcW]
    | @cons c v X V L h _ ih =>
      obtain ⟨ih, ib⟩ := ih
      have w : (lcW ((c, X) :: L) : ℤ) = |c| + lcW L := by change ((c.natAbs + lcW L : ℕ) : ℤ) = _; push_cast; rw [Int.abs_eq_natAbs]
      constructor
      · cases c with
        | ofNat n =>
          have w' : (lcW ((Int.ofNat n, X) :: L) : ℤ) = n + lcW L := by change ((n + lcW L : ℕ) : ℤ) = _; push_cast; ring
          change ((mul1 n X + lcN _ L : ℕ) : ℤ) = _
          rw [Nat.cast_add, ih, mul1_eq, Nat.cast_mul, h.eq, mul_sum, ← sum_add_distrib, w']
          exact sum_congr rfl fun j _ => by change _ = (n * v j + lcV V j + _) * _; ring
        | negSucc n =>
          have w' : (lcW ((Int.negSucc n, X) :: L) : ℤ) = (n + 1) + lcW L := by change ((n + 1 + lcW L : ℕ) : ℤ) = _; push_cast; ring
          change ((mul1 (n + 1) (Nat.sub _ X) + lcN _ L : ℕ) : ℤ) = _
          rw [Nat.cast_add, ih, mul1_eq, Nat.cast_mul, (rep_neg h P.pos hm).eq, mul_sum, ← sum_add_distrib, w']
          exact sum_congr rfl fun j _ => by change _ = (Int.negSucc n * v j + lcV V j + _) * _; rw [Int.negSucc_eq]; push_cast; ring
      · intro j hj
        rw [w, add_mul]
        refine (abs_add_le _ _).trans (add_le_add ?_ (ib j hj))
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bd j hj) (abs_nonneg _)
  have b' : ∀ j < D, |lcV V j| ≤ m' := fun j hj => (k.2 j hj).trans (by exact_mod_cast hb)
  refine ⟨b', ?_⟩
  have t : (lcN (Nat.mul (Nat.mul 2 β) (rp W D)) L : ℤ) + β * rp W D - β * lcW L * rp W D = ∑ j ∈ range D, (lcV V j + β) * 2 ^ (W * j) := by
    rw [k.1, r, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  have p : 0 ≤ ∑ j ∈ range D, (lcV V j + β) * (2 : ℤ) ^ (W * j) := sum_nonneg fun j hj => by
    have := (abs_le.mp (b' j (mem_range.mp hj))).1
    have : (m' : ℤ) ≤ β := by exact_mod_cast hm'
    exact mul_nonneg (by linarith) (by positivity)
  rw [← t] at p ⊢
  unfold lcX
  change ((lcN _ L + β * rp W D - β * lcW L * rp W D : ℕ) : ℤ) = _
  rw [Nat.cast_sub (by have : ((β * lcW L * rp W D : ℕ) : ℤ) ≤ (lcN (Nat.mul (Nat.mul 2 β) (rp W D)) L + β * rp W D : ℕ) := by push_cast; linarith
                       exact_mod_cast this)]
  push_cast; ring

#print axioms op_rep
#print axioms lc_rep
#print axioms rep_inj

end FCP.DigitArrays
