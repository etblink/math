import DigitDots

/-! LOCAL CANDIDATE, not qualified. A cheaper level operator: entries grouped by their offset.

A group `(d, up, S)` moves the digits `q ∈ S` of stride `s` to `q + d` or `q - d`: one mask, one shift. `side_eq` is the sum over
the groups and levels, `pair_eq` the value `Σ_j (sumV N L v) j 2^(W j)` of a matrix written as positive minus negative
groups. `limb_dot`: inner products of narrow arrays through three limbs. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace FCP.DigitArrays
open Finset

abbrev Grp := ℕ × Bool × List ℕ
/-- `Σ_{q ∈ S} 2^(W q s)`. -/
def pw (W s : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: S => Nat.add (p2 (Nat.mul W (Nat.mul q s))) (pw W s S)
def msk (W D N s : ℕ) (S : List ℕ) : ℕ := Nat.mul (full W (mb W D N s)) (pw W s S)
def mvg (W s : ℕ) (g : Grp) (T : ℕ) : ℕ := match g.2.1 with
  | true => Nat.shiftLeft T (Nat.mul W (Nat.mul g.1 s))
  | false => Nat.shiftRight T (Nat.mul W (Nat.mul g.1 s))
def grpN (W D N s X : ℕ) (g : Grp) : ℕ := mvg W s g (Nat.land X (msk W D N s g.2.2))
def tgq (g : Grp) (q : ℕ) : ℕ := match g.2.1 with | true => q + g.1 | false => q - g.1
/-- A group is admissible. -/
def okG (N : ℕ) (g : Grp) : Bool := decide g.2.2.Nodup && g.2.2.all fun q => Nat.ble (Nat.succ q) N && (match g.2.1 with | true => Nat.ble (Nat.succ (q + g.1)) N | false => Nat.ble g.1 q)

section Group
variable {W N s h : ℕ} (hW : 0 < W) (hN : 0 < N) (hs : 0 < s)
include hW hN hs

/-- The sum over the positions with digit zero. -/
theorem sel_sum (S : List ℕ) (hS : S.Nodup) (hq : ∀ q ∈ S, q < N) (f : ℕ → ℕ) :
    ∑ j ∈ range (s * N * h), (if j / s % N ∈ S then f j else 0) = ∑ j ∈ range (s * N * h) with j / s % N = 0, (S.map fun q => f (j + q * s)).sum := by
  rw [split N s h hN hs]
  refine sum_congr rfl fun j hj => ?_
  have hz := (mem_filter.mp hj).2
  rw [← List.sum_toFinset _ hS, ← sum_subset (s₁ := S.toFinset) (s₂ := range N) (fun q hq' => mem_range.mpr (hq q (List.mem_toFinset.mp hq')))]
  · refine sum_congr rfl fun q hq' => ?_
    rw [(dig_shift hs (hq q (List.mem_toFinset.mp hq')) hz).1, ite_eq_left (List.mem_toFinset.mp hq')]
  · intro q hq' n
    rw [(dig_shift hs (mem_range.mp hq') hz).1, ite_eq_right fun e => n (List.mem_toFinset.mpr e)]

theorem pw_eq : ∀ S : List ℕ, pw W s S = (S.map fun q => 2 ^ (W * (q * s))).sum
  | [] => rfl
  | q :: S => by rw [List.map_cons, List.sum_cons, ← pw_eq S]; change p2 _ + _ = _; rw [p2_eq]; rfl
theorem msk_eq (S : List ℕ) (hS : S.Nodup) (hq : ∀ q ∈ S, q < N) : msk W (s * N * h) N s S = ∑ j ∈ range (s * N * h), (if j / s % N ∈ S then 2 ^ W - 1 else 0) * 2 ^ (W * j) := by
  have e := sel_sum hW hN hs (h := h) S hS hq fun j => (2 ^ W - 1) * 2 ^ (W * j)
  simp only [ite_mul, zero_mul]
  rw [e]
  change full W (mb W (s * N * h) N s) * pw W s S = _
  rw [full_eq hW hN hs, pw_eq hW hN hs]
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun q _ => by rw [mul_add, pow_add]; ring)

/-- **One group.** -/
theorem grp_eq {d : ℕ → ℕ} (hd : ∀ j, d j < 2 ^ W) (g : Grp) (ok : okG N g = true) :
    grpN W (s * N * h) N s (∑ j ∈ range (s * N * h), d j * 2 ^ (W * j)) g = ∑ j ∈ range (s * N * h) with j / s % N = 0, (g.2.2.map fun q => d (j + q * s) * 2 ^ (W * (j + tgq g q * s))).sum := by
  obtain ⟨e, u, S⟩ := g
  unfold okG at ok
  rw [Bool.and_eq_true] at ok
  have hS := of_decide_eq_true ok.1
  have ha := List.all_eq_true.mp ok.2
  have hq : ∀ q ∈ S, q < N := fun q hq => by have := ha q hq; rw [Bool.and_eq_true] at this; exact Nat.le_of_ble_eq_true this.1
  have hm : ∀ j, (if j / s % N ∈ S then 2 ^ W - 1 else 0) < 2 ^ W := fun j => by have := Nat.two_pow_pos W; split_ifs <;> omega
  have l : Nat.land (∑ j ∈ range (s * N * h), d j * 2 ^ (W * j)) (msk W (s * N * h) N s S) = ∑ j ∈ range (s * N * h) with j / s % N = 0, (S.map fun q => d (j + q * s) * 2 ^ (W * (j + q * s))).sum := by
    rw [msk_eq hW hN hs S hS hq, land_dig hW hd hm, ← sel_sum hW hN hs S hS hq fun j => d j * 2 ^ (W * j)]
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hd j)]
    · rw [Nat.and_zero, zero_mul]
  unfold grpN
  change mvg W s (e, u, S) (Nat.land _ (msk W (s * N * h) N s S)) = _
  rw [l]
  cases u with
  | true =>
    change _ <<< (W * (e * s)) = _
    rw [Nat.shiftLeft_eq, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    change _ = _ * 2 ^ (W * (j + (q + e) * s))
    rw [mul_assoc, ← pow_add]; congr 2; ring
  | false =>
    change _ >>> (W * (e * s)) = _
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _) ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun q hq' => ?_)
    have := ha q hq'; rw [Bool.and_eq_true] at this
    have le : e ≤ q := Nat.le_of_ble_eq_true this.2
    change _ = _ * 2 ^ (W * (j + (q - e) * s)) * _
    rw [mul_assoc, ← pow_add]; congr 2
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left]; ring
end Group

/-! ### Groups and entries -/
def grpS (W D N s X : ℕ) : List Grp → ℕ
  | [] => 0
  | g :: G => Nat.add (grpN W D N s X g) (grpS W D N s X G)
/-- One sign of a matrix, all strides. -/
def side (W D N X : ℕ) (G : List Grp) : List ℕ → ℕ
  | [] => 0
  | s :: L => Nat.add (grpS W D N s X G) (side W D N X G L)
/-- Entries `(r, q)` of a list of groups. -/
def entG (G : List Grp) : List (ℕ × ℕ) := (G.map fun g => g.2.2.map fun q => (tgq g q, q)).flatten
def entM (N : ℕ) (M : Mat) : List (ℕ × ℕ × ℤ) := ((List.range N).map fun r => (M.getD r []).map fun e => (r, e.1, e.2)).flatten

theorem sum_flat {α β : Type*} [AddCommMonoid β] (f : α → β) : ∀ L : List (List α), (L.flatten.map f).sum = (L.map fun l => (l.map f).sum).sum
  | [] => rfl
  | l :: L => by rw [List.flatten_cons, List.map_append, List.sum_append, sum_flat f L, List.map_cons, List.sum_cons]

theorem sum_list_range {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- `Pos` and `Neg` groups describe `M`. -/
def okM (N : ℕ) (M : Mat) (P Q : List Grp) : Bool :=
  (P.all (okG N) && Q.all (okG N)) && (entM N M).isPerm ((entG P).map (fun e => (e.1, e.2, 1)) ++ (entG Q).map fun e => (e.1, e.2, -1))
theorem okM_sum {N : ℕ} {M : Mat} {P Q : List Grp} (h : okM N M P Q = true) (hM : ∀ row ∈ M, ∀ q ∈ row, q.1 < N) (hl : M.length = N) (x b : ℕ → ℤ) :
    ((entG P).map fun e => x e.2 * b e.1).sum - ((entG Q).map fun e => x e.2 * b e.1).sum = ∑ r ∈ range N, rowV (M.getD r []) x * b r := by
  unfold okM at h
  rw [Bool.and_eq_true] at h
  have p := (List.isPerm_iff.mp h.2).map fun e : ℕ × ℕ × ℤ => e.2.2 * x e.2.1 * b e.1
  have p := p.sum_eq
  rw [List.map_append, List.sum_append, List.map_map, List.map_map] at p
  have l : ((entM N M).map fun e : ℕ × ℕ × ℤ => e.2.2 * x e.2.1 * b e.1).sum = ∑ r ∈ range N, rowV (M.getD r []) x * b r := by
    unfold entM
    rw [sum_flat, List.map_map, ← sum_list_range]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    change (((M.getD r []).map fun e => (r, e.1, e.2)).map _).sum = _
    rw [List.map_map]; unfold rowV; rw [← List.sum_map_mul_right]; rfl
  rw [← l, p, sub_eq_add_neg, ← neg_one_mul, ← List.sum_map_mul_left]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun e _ => ?_)) (congrArg List.sum (List.map_congr_left fun e _ => ?_))
  · change _ = 1 * x e.2 * b e.1; ring
  · change _ = -1 * x e.2 * b e.1; ring

/-! ### All strides -/
/-- Admissible strides. -/
def okS' (D N : ℕ) (L : List ℕ) : Prop := ∀ s ∈ L, 0 < s ∧ ∃ h, D = s * N * h

theorem grpS_eq {W N s h : ℕ} (hW : 0 < W) (hN : 0 < N) (hs : 0 < s) {d : ℕ → ℕ} (hd : ∀ j, d j < 2 ^ W) : ∀ G : List Grp, (G.all (okG N)) = true →
    grpS W (s * N * h) N s (∑ j ∈ range (s * N * h), d j * 2 ^ (W * j)) G = ∑ j ∈ range (s * N * h) with j / s % N = 0, ((entG G).map fun e => d (j + e.2 * s) * 2 ^ (W * (j + e.1 * s))).sum
  | [], _ => (sum_eq_zero fun _ _ => rfl).symm
  | g :: G, k => by
    rw [List.all_cons, Bool.and_eq_true] at k
    have ih := grpS_eq hW hN hs hd (h := h) G k.2
    change grpN _ _ _ _ _ g + grpS _ _ _ _ _ G = _
    rw [ih, grp_eq hW hN hs hd g k.1, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold entG; rw [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.map_map]; rfl

/-- Values on whole arrays, natural digits. -/
theorem level_pair {W N s h : ℕ} (hW : 0 < W) (hN : 0 < N) (hs : 0 < s) {d : ℕ → ℕ} (hd : ∀ j, d j < 2 ^ W) {M : Mat} {P Q : List Grp} (ok : okM N M P Q = true)
    (hM : ∀ row ∈ M, ∀ q ∈ row, q.1 < N) (hl : M.length = N) :
    (grpS W (s * N * h) N s (∑ j ∈ range (s * N * h), d j * 2 ^ (W * j)) P : ℤ) - grpS W (s * N * h) N s (∑ j ∈ range (s * N * h), d j * 2 ^ (W * j)) Q =
      ∑ j ∈ range (s * N * h), lv M N s (fun j => (d j : ℤ)) j * 2 ^ (W * j) := by
  have a := ok
  unfold okM at a; rw [Bool.and_eq_true, Bool.and_eq_true] at a
  rw [grpS_eq hW hN hs hd P a.1.1, grpS_eq hW hN hs hd Q a.1.2, split N s h hN hs]
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hz := (mem_filter.mp hj).2
  have k := okM_sum ok hM hl (fun q => (d (j + q * s) : ℤ)) (fun r => 2 ^ (W * (j + r * s)))
  have c (G : List Grp) : ((((entG G).map fun e => d (j + e.2 * s) * 2 ^ (W * (j + e.1 * s))).sum : ℕ) : ℤ) = ((entG G).map fun e => (d (j + e.2 * s) : ℤ) * 2 ^ (W * (j + e.1 * s))).sum := by
    rw [Nat.cast_list_sum, List.map_map]; exact congrArg List.sum (List.map_congr_left fun e _ => by simp)
  rw [c, c, k]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨x, y⟩ := dig_shift hs (mem_range.mp hr) hz
  unfold lv; rw [x]; simp only [y]

/-- Row sums shifted by four. -/
def rsN (W s : ℕ) : ℕ → Mat → ℕ
  | _, [] => 0
  | r, row :: M => Nat.add (Nat.mul (Int.toNat (4 + (row.map Prod.snd).sum)) (p2 (Nat.mul W (Nat.mul r s)))) (rsN W s (Nat.succ r) M)
def csN (W D N : ℕ) (M : Mat) : List ℕ → ℕ
  | [] => 0
  | s :: L => Nat.add (Nat.mul (mb W D N s) (rsN W s 0 M)) (csN W D N M L)
/-- Row sums at least `-4`. -/
def okR (M : Mat) : Bool := M.all fun row => decide (-4 ≤ (row.map Prod.snd).sum)

theorem rsN_eq {W s : ℕ} : ∀ (M : Mat) (r : ℕ), okR M = true → (rsN W s r M : ℤ) = ∑ i ∈ range M.length, (4 + rowV (M.getD i []) fun _ => 1) * 2 ^ (W * ((r + i) * s))
  | [], _, _ => rfl
  | row :: M, r, h => by
    unfold okR at h; rw [List.all_cons, Bool.and_eq_true] at h
    have ih := rsN_eq (W := W) (s := s) M (r + 1) h.2
    have p : -4 ≤ (row.map Prod.snd).sum := of_decide_eq_true h.1
    change ((Int.toNat (4 + (row.map Prod.snd).sum) * p2 (W * (r * s)) + rsN W s (r + 1) M : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, Nat.cast_mul, Int.toNat_of_nonneg (by linarith), p2_eq, List.length_cons, sum_range_succ', add_comm]
    push_cast
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) ?_
    · rw [List.getD_cons_succ, show r + 1 + i = r + (i + 1) by ring]
    · rw [List.getD_cons_zero, add_zero]; unfold rowV; simp only [mul_one]

theorem cs_level {W N s h : ℕ} (hW : 0 < W) (hN : 0 < N) (hs : 0 < s) {M : Mat} (hl : M.length = N) (hr : okR M = true) :
    ((mb W (s * N * h) N s * rsN W s 0 M : ℕ) : ℤ) = ∑ j ∈ range (s * N * h), (4 + lv M N s (fun _ => 1) j) * 2 ^ (W * j) := by
  rw [split N s h hN hs, Nat.cast_mul, rsN_eq M 0 hr, mb_eq hW hN hs, hl]; push_cast
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨x, y⟩ := dig_shift hs (mem_range.mp hr) (mem_filter.mp hj).2
  unfold lv; rw [x, zero_add, mul_add, pow_add]; ring

/-- Positive and negative parts of the image, offset removed. -/
def posN (W D N β X : ℕ) (P : List Grp) (L : List ℕ) : ℕ := Nat.add (side W D N X P L) (Nat.mul (Nat.mul β (Nat.mul 4 L.length)) (rp W D))
def negN (W D N β X : ℕ) (M : Mat) (Q : List Grp) (L : List ℕ) : ℕ := Nat.add (side W D N X Q L) (Nat.mul β (csN W D N M L))

theorem pair_eq {W D N β m : ℕ} (PW : Par W β) (hN : 0 < N) {v : ℕ → ℤ} {X : ℕ} (hX : Rep W D β m v X) (hm : m ≤ β) {M : Mat} {P Q : List Grp} (ok : okM N M P Q = true)
    (hM : ∀ row ∈ M, ∀ q ∈ row, q.1 < N) (hl : M.length = N) (hr : okR M = true) : ∀ L : List ℕ, okS' D N L →
    (posN W D N β X P L : ℤ) - negN W D N β X M Q L = ∑ j ∈ range D, sumV N (L.map fun s => (s, M)) v j * 2 ^ (W * j)
  | [], _ => by
    have : posN W D N β X P [] = 0 := by unfold posN side; change 0 + β * (4 * 0) * _ = 0; ring
    have e : negN W D N β X M Q [] = 0 := by unfold negN side csN; change 0 + β * 0 = 0; ring
    rw [this, e]; exact (sum_eq_zero fun j _ => by unfold sumV; simp).symm
  | s :: L, h => by
    have ih := pair_eq PW hN hX hm ok hM hl hr L fun s' hs => h s' (List.mem_cons_of_mem _ hs)
    obtain ⟨hs, g, rfl⟩ := h s List.mem_cons_self
    have hd := dg_lt PW hX.bd hm
    have eX := rep_nat hX hm
    have a := level_pair PW.pos hN hs hd (h := g) ok hM hl
    rw [← eX] at a
    have c := cs_level PW.pos hN hs (h := g) hl hr
    have e1 : (posN W (s * N * g) N β X P (s :: L) : ℤ) = grpS W (s * N * g) N s X P + posN W (s * N * g) N β X P L + β * 4 * rp W (s * N * g) := by
      change ((grpS W (s * N * g) N s X P + side W (s * N * g) N X P L + β * (4 * (L.length + 1)) * rp W (s * N * g) : ℕ) : ℤ) = grpS W (s * N * g) N s X P + ((side W (s * N * g) N X P L + β * (4 * L.length) * rp W (s * N * g) : ℕ) : ℤ) + _
      push_cast; ring
    have e2 : (negN W (s * N * g) N β X M Q (s :: L) : ℤ) = grpS W (s * N * g) N s X Q + negN W (s * N * g) N β X M Q L + β * ((mb W (s * N * g) N s * rsN W s 0 M : ℕ) : ℤ) := by
      change ((grpS W (s * N * g) N s X Q + side W (s * N * g) N X Q L + β * (mb W (s * N * g) N s * rsN W s 0 M + csN W (s * N * g) N M L) : ℕ) : ℤ) = grpS W (s * N * g) N s X Q + ((side W (s * N * g) N X Q L + β * csN W (s * N * g) N M L : ℕ) : ℤ) + _
      push_cast; ring
    have sv (j) : sumV N ((s :: L).map fun s => (s, M)) v j = lv M N s v j + sumV N (L.map fun s => (s, M)) v j := by unfold sumV; rw [List.map_cons, List.map_cons, List.sum_cons]
    have key : ∀ j ∈ range (s * N * g), lv M N s (fun j => (dg (s * N * g) β v j : ℤ)) j = lv M N s v j + β * lv M N s (fun _ => 1) j := fun j hj => by
      have hj := mem_range.mp hj
      have hl' : j / s % N < M.length := by rw [hl]; exact Nat.mod_lt _ hN
      unfold lv
      have p : ∀ row : List (ℕ × ℤ), (∀ q ∈ row, q.1 < N) → rowV row (fun q => (dg (s * N * g) β v (j - j / s % N * s + q * s) : ℤ)) = rowV row (fun q => v (j - j / s % N * s + q * s)) + β * rowV row (fun _ => 1) := by
        intro row hrow
        unfold rowV; rw [← List.sum_map_mul_left, ← List.sum_map_add]
        refine congrArg List.sum (List.map_congr_left fun e he => ?_)
        have lt : j - j / s % N * s + e.1 * s < s * N * g := by
          have q := hrow e he
          have z : (j - j / s % N * s) / s % N = 0 := by
            have : (j - j / s % N * s) / s = j / s - j / s % N := by rw [mul_comm, Nat.sub_mul_div]
            rw [this]; exact (Nat.dvd_iff_mod_eq_zero).mp (Nat.dvd_sub_mod _)
          have u := split N s g hN hs fun i => if i < s * N * g then 0 else 1
          rw [sum_eq_zero fun i hi => ite_eq_left (mem_range.mp hi)] at u
          have k := (sum_eq_zero_iff.mp u.symm) (j - j / s % N * s) (mem_filter.mpr ⟨mem_range.mpr (by omega), z⟩)
          have k2 := (sum_eq_zero_iff.mp k) e.1 (mem_range.mpr q)
          by_contra c; rw [ite_eq_right c] at k2; exact absurd k2 one_ne_zero
        dsimp only; rw [dg_cast hX.bd hm lt]; ring
      exact p _ fun q hq => hM _ (by rw [List.getD_eq_getElem _ _ hl']; exact List.getElem_mem hl') q hq
    rw [e1, e2, c]
    have r : ((rp W (s * N * g) : ℕ) : ℤ) = ∑ j ∈ range (s * N * g), 2 ^ (W * j) := by rw [rp_eq PW.pos]; push_cast; rfl
    have t : ∑ j ∈ range (s * N * g), lv M N s (fun j => (dg (s * N * g) β v j : ℤ)) j * 2 ^ (W * j) = ∑ j ∈ range (s * N * g), lv M N s v j * 2 ^ (W * j) + β * ∑ j ∈ range (s * N * g), (4 + lv M N s (fun _ => 1) j) * 2 ^ (W * j) - β * 4 * ∑ j ∈ range (s * N * g), 2 ^ (W * j) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j hj => by rw [key j hj]; ring
    have f : ∑ j ∈ range (s * N * g), sumV N ((s :: L).map fun s => (s, M)) v j * 2 ^ (W * j) = ∑ j ∈ range (s * N * g), lv M N s v j * 2 ^ (W * j) + ∑ j ∈ range (s * N * g), sumV N (L.map fun s => (s, M)) v j * 2 ^ (W * j) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by rw [sv, add_mul]
    rw [f, ← ih, r]
    linear_combination a + t

/-! ### Narrow inner products -/
/-- Limb `a` (of `b` bits) of every digit. -/
def limb (W D b a X : ℕ) : ℕ := Nat.land (Nat.shiftRight X (Nat.mul b a)) (Nat.mul (Nat.sub (Nat.pow 2 b) 1) (rp W D))

theorem limb_eq {W D b a : ℕ} (hW : 0 < W) (hb : b * a + b ≤ W) {d : ℕ → ℕ} (hd : ∀ j, d j < 2 ^ W) :
    limb W D b a (∑ j ∈ range D, d j * 2 ^ (W * j)) = ∑ j ∈ range D, (d j / 2 ^ (b * a) % 2 ^ b) * 2 ^ (W * j) := by
  have hm : ∀ j : ℕ, (fun _ : ℕ => 2 ^ b - 1) j < 2 ^ W := fun _ => by
    have : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.two_pow_pos b
    change 2 ^ b - 1 < 2 ^ W; omega
  have hr : ∀ j, d j / 2 ^ (b * a) % 2 ^ b < 2 ^ W := fun j => (Nat.mod_lt _ (Nat.two_pow_pos b)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have eM : (2 ^ b - 1) * rp W D = ∑ i ∈ range D, (fun _ : ℕ => 2 ^ b - 1) i * 2 ^ (W * i) := by rw [rp_eq hW, mul_sum]
  unfold limb
  change ((_ >>> (b * a)) &&& ((2 ^ b - 1) * rp W D)) = _
  rw [eM]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, tb hW hd, tb hW hm, tb hW hr, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  have e := Nat.div_add_mod i W
  by_cases h : i % W < b
  · have q : b * a + i = W * (i / W) + (b * a + i % W) := by omega
    have l : b * a + i % W < W := by omega
    rw [q, Nat.mul_add_div hW, Nat.div_eq_of_lt l, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt l]
    simp [h, add_comm]
    intro hD _; exact hD
  · simp [h]

/-- Raw digit `D - 1` of the product. -/
def cvN (W D X Y : ℕ) : ℕ := Nat.mod (Nat.shiftRight (Nat.mul X Y) (Nat.mul W (Nat.pred D))) (Nat.pow 2 W)
theorem cv_eq {W D c c' : ℕ} (hW : 0 < W) (hD : 0 < D) {x y : ℕ → ℕ} (hx : ∀ j < D, x j < c) (hy : ∀ j < D, y j < c') (hb : D * (c * c') < 2 ^ W) :
    cvN W D (∑ j ∈ range D, x j * 2 ^ (W * j)) (∑ j ∈ range D, y j * 2 ^ (W * j)) = ∑ j ∈ range D, x j * y (D - 1 - j) := by
  let x' := fun j => if j < D then x j else 0
  let y' := fun j => if j < D then y j else 0
  have ex (f : ℕ → ℕ) : ∑ j ∈ range D, f j * 2 ^ (W * j) = ∑ j ∈ range D, (if j < D then f j else 0) * (2 ^ W) ^ j := sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range.mp hj), pow_mul]
  have zx : ∀ j, D ≤ j → x' j = 0 := fun j h => ite_eq_right (not_lt.mpr h)
  have zy : ∀ j, D ≤ j → y' j = 0 := fun j h => ite_eq_right (not_lt.mpr h)
  let C := fun n => ∑ p ∈ antidiagonal n, x' p.1 * y' p.2
  have cb : ∀ n, C n < 2 ^ W := fun n => by
    refine lt_of_le_of_lt ?_ hb
    dsimp only [C]; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => x' i * y' j)]
    have t : ∀ i, x' i * y' (n - i) ≤ if i < D then c * c' else 0 := fun i => by
      by_cases hi : i < D
      · rw [ite_eq_left hi]
        have a : x' i ≤ c := by dsimp only [x']; rw [ite_eq_left hi]; exact (hx i hi).le
        have b : y' (n - i) ≤ c' := by
          dsimp only [y']; split_ifs with h
          · exact (hy _ h).le
          · exact Nat.zero_le _
        exact Nat.mul_le_mul a b
      · rw [ite_eq_right hi, zx i (not_lt.mp hi), zero_mul]
    refine (sum_le_sum fun i _ => t i).trans ?_
    rw [← sum_filter]
    refine (sum_le_sum_of_subset (t := range D) fun i hi => mem_range.mpr (mem_filter.mp hi).2).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  have pr : (∑ j ∈ range D, x j * 2 ^ (W * j)) * (∑ j ∈ range D, y j * 2 ^ (W * j)) = ∑ n ∈ range (2 * D), C n * 2 ^ (W * n) := by
    rw [ex x, ex y]; simp only [pow_mul]; exact conv x' y' zx zy
  change Nat.mod (Nat.shiftRight ((∑ j ∈ range D, x j * 2 ^ (W * j)) * (∑ j ∈ range D, y j * 2 ^ (W * j))) (W * (D - 1))) (2 ^ W) = _
  rw [pr, dig_get hW cb (by omega)]
  dsimp only [C]; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => x' i * y' j), show (D - 1).succ = D by omega]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  dsimp only [x', y']; rw [ite_eq_left hj, ite_eq_left (by omega)]

/-- Three limbs of a digit. -/
theorem three {b x : ℕ} (h : x < 2 ^ (3 * b)) : x = x / 2 ^ (b * 0) % 2 ^ b + 2 ^ b * (x / 2 ^ (b * 1) % 2 ^ b) + 2 ^ (2 * b) * (x / 2 ^ (b * 2) % 2 ^ b) := by
  have p := Nat.two_pow_pos b
  have a := Nat.div_add_mod x (2 ^ b)
  have c := Nat.div_add_mod (x / 2 ^ b) (2 ^ b)
  have e : x / 2 ^ (b * 2) = x / 2 ^ b / 2 ^ b := by rw [Nat.div_div_eq_div_mul, ← pow_add, mul_two]
  have l : x / 2 ^ b / 2 ^ b < 2 ^ b := by
    rw [← e]; refine Nat.div_lt_of_lt_mul (h.trans_eq ?_); rw [← pow_add]; ring_nf
  rw [mul_zero, pow_zero, Nat.div_one, mul_one, e, Nat.mod_eq_of_lt l, show 2 ^ (2 * b) = 2 ^ b * 2 ^ b by rw [← pow_add]; ring_nf]
  generalize x / 2 ^ b / 2 ^ b = t at *
  generalize x / 2 ^ b % 2 ^ b = u at *
  generalize x % 2 ^ b = w at *
  rw [← a, ← c]; ring
/-- `Σ x_j y_{D-1-j}` from the limbs. -/
def ldN (W D b X Y : ℕ) : ℕ :=
  Nat.add (cvN W D (limb W D b 0 X) (limb W D b 0 Y)) (Nat.add (Nat.mul (Nat.pow 2 b) (Nat.add (cvN W D (limb W D b 0 X) (limb W D b 1 Y)) (cvN W D (limb W D b 1 X) (limb W D b 0 Y))))
    (Nat.add (Nat.mul (Nat.pow 2 (Nat.mul 2 b)) (Nat.add (cvN W D (limb W D b 0 X) (limb W D b 2 Y)) (Nat.add (cvN W D (limb W D b 1 X) (limb W D b 1 Y)) (cvN W D (limb W D b 2 X) (limb W D b 0 Y)))))
      (Nat.add (Nat.mul (Nat.pow 2 (Nat.mul 3 b)) (Nat.add (cvN W D (limb W D b 1 X) (limb W D b 2 Y)) (cvN W D (limb W D b 2 X) (limb W D b 1 Y)))) (Nat.mul (Nat.pow 2 (Nat.mul 4 b)) (cvN W D (limb W D b 2 X) (limb W D b 2 Y))))))

theorem ld_eq {W D b : ℕ} (hW : 0 < W) (hD : 0 < D) (hb : 3 * b ≤ W) (hr : D * (2 ^ b * 2 ^ b) < 2 ^ W) {x y : ℕ → ℕ} (hx : ∀ j, x j < 2 ^ (3 * b)) (hy : ∀ j, y j < 2 ^ (3 * b)) :
    ldN W D b (∑ j ∈ range D, x j * 2 ^ (W * j)) (∑ j ∈ range D, y j * 2 ^ (W * j)) = ∑ j ∈ range D, x j * y (D - 1 - j) := by
  have w {z : ℕ → ℕ} (hz : ∀ j, z j < 2 ^ (3 * b)) (j) : z j < 2 ^ W := (hz j).trans_le (Nat.pow_le_pow_right (by norm_num) hb)
  have c (a a' : ℕ) (ha : b * a + b ≤ W) (ha' : b * a' + b ≤ W) := cv_eq hW hD (x := fun j => x j / 2 ^ (b * a) % 2 ^ b) (y := fun j => y j / 2 ^ (b * a') % 2 ^ b) (c := 2 ^ b) (c' := 2 ^ b)
    (fun j _ => Nat.mod_lt _ (Nat.two_pow_pos b)) (fun j _ => Nat.mod_lt _ (Nat.two_pow_pos b)) hr
  have h0 : b * 0 + b ≤ W := by omega
  have h1 : b * 1 + b ≤ W := by omega
  have h2 : b * 2 + b ≤ W := by omega
  change _ + (2 ^ b * (_ + _) + (2 ^ (2 * b) * (_ + (_ + _)) + (2 ^ (3 * b) * (_ + _) + 2 ^ (4 * b) * _))) = _
  rw [limb_eq hW h0 (w hx), limb_eq hW h1 (w hx), limb_eq hW h2 (w hx), limb_eq hW h0 (w hy), limb_eq hW h1 (w hy), limb_eq hW h2 (w hy),
    c 0 0 h0 h0, c 0 1 h0 h1, c 1 0 h1 h0, c 0 2 h0 h2, c 1 1 h1 h1, c 2 0 h2 h0, c 1 2 h1 h2, c 2 1 h2 h1, c 2 2 h2 h2]
  simp only [mul_add, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [three (hx j), three (hy (D - 1 - j))]
  have p3 : 2 ^ (3 * b) = 2 ^ b * 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
  have p4 : 2 ^ (4 * b) = 2 ^ (2 * b) * 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
  have p2 : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [← pow_add]; ring_nf
  rw [p3, p4, p2]; ring

/-- Digit sum through the limbs. -/
def dsN (W D b X : ℕ) : ℕ :=
  Nat.add (Nat.mod (limb W D b 0 X) (Nat.sub (Nat.pow 2 W) 1)) (Nat.add (Nat.mul (Nat.pow 2 b) (Nat.mod (limb W D b 1 X) (Nat.sub (Nat.pow 2 W) 1))) (Nat.mul (Nat.pow 2 (Nat.mul 2 b)) (Nat.mod (limb W D b 2 X) (Nat.sub (Nat.pow 2 W) 1))))
theorem ds_eq {W D b : ℕ} (hW : 0 < W) (hb : 3 * b ≤ W) (hr : D * 2 ^ b + 1 < 2 ^ W) {x : ℕ → ℕ} (hx : ∀ j, x j < 2 ^ (3 * b)) :
    dsN W D b (∑ j ∈ range D, x j * 2 ^ (W * j)) = ∑ j ∈ range D, x j := by
  have w (j) : x j < 2 ^ W := (hx j).trans_le (Nat.pow_le_pow_right (by norm_num) hb)
  have c (a : ℕ) : Nat.mod (∑ j ∈ range D, (x j / 2 ^ (b * a) % 2 ^ b) * 2 ^ (W * j)) (2 ^ W - 1) = ∑ j ∈ range D, x j / 2 ^ (b * a) % 2 ^ b := by
    refine mod_sum hW ?_
    have : ∑ j ∈ range D, x j / 2 ^ (b * a) % 2 ^ b ≤ D * 2 ^ b := by
      refine (sum_le_card_nsmul _ _ _ fun j _ => (Nat.mod_lt _ (Nat.two_pow_pos b)).le).trans ?_
      rw [card_range, smul_eq_mul]
    omega
  change Nat.mod _ (2 ^ W - 1) + (2 ^ b * Nat.mod _ (2 ^ W - 1) + 2 ^ (2 * b) * Nat.mod _ (2 ^ W - 1)) = _
  rw [limb_eq hW (by omega : b * 0 + b ≤ W) w, limb_eq hW (by omega : b * 1 + b ≤ W) w, limb_eq hW (by omega : b * 2 + b ≤ W) w, c, c, c, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [← add_assoc]; exact (three (hx j)).symm

/-- `Σ_j u j v j`, narrow digits: `β < 2^(3b-1)`. -/
def dotL (W D b β X Y : ℕ) : ℤ :=
  Int.sub (Int.ofNat (Nat.add (ldN W D b X Y) (Nat.mul D (Nat.mul β β)))) (Int.ofNat (Nat.mul β (Nat.add (dsN W D b X) (dsN W D b Y))))

theorem dotL_rep {W D b β m m' : ℕ} {u v v' : ℕ → ℤ} {X Y : ℕ} (P : Par W β) (hD : 0 < D) (hX : Rep W D β m u X) (hY : Rep W D β m' v' Y) (hm : m ≤ β) (hm' : m' ≤ β)
    (hv : ∀ j < D, v' j = v (D - 1 - j)) (hb : 3 * b ≤ W) (hr : D * (2 ^ b * 2 ^ b) < 2 ^ W) (h2 : 2 * β < 2 ^ (3 * b)) (hs : D * 2 ^ b + 1 < 2 ^ W) : ∑ j ∈ range D, u j * v j = dotL W D b β X Y := by
  have q {m : ℕ} {w : ℕ → ℤ} {X : ℕ} (h : Rep W D β m w X) (hm : m ≤ β) (i) : dg D β w i ≤ 2 * β := by
    by_cases hi : i < D
    · have a := dg_cast h.bd hm hi
      have b := (abs_le.mp (h.bd i hi)).2
      have : (m : ℤ) ≤ β := by exact_mod_cast hm
      have : (dg D β w i : ℤ) ≤ ((2 * β : ℕ) : ℤ) := by rw [a]; push_cast; linarith
      exact_mod_cast this
    · unfold dg; rw [ite_eq_right hi]; omega
  have eX := rep_nat hX hm
  have eY := rep_nat hY hm'
  have g : ldN W D b X Y = ∑ j ∈ range D, dg D β u j * dg D β v' (D - 1 - j) := by
    nth_rw 1 [eX, eY]
    exact ld_eq P.pos hD hb hr (fun j => (q hX hm j).trans_lt h2) (fun j => (q hY hm' j).trans_lt h2)
  have sX : dsN W D b X = ∑ j ∈ range D, dg D β u j := by nth_rw 1 [eX]; exact ds_eq P.pos hb hs fun j => (q hX hm j).trans_lt h2
  have sY : dsN W D b Y = ∑ j ∈ range D, dg D β v' (D - 1 - j) := by nth_rw 1 [eY]; rw [ds_eq P.pos hb hs fun j => (q hY hm' j).trans_lt h2, sum_range_reflect]
  have k : dotL W D b β X Y = ((ldN W D b X Y + D * (β * β) : ℕ) : ℤ) - ((β * (dsN W D b X + dsN W D b Y) : ℕ) : ℤ) := rfl
  rw [k, g, sX, sY, ← sum_add_distrib]
  push_cast
  rw [mul_sum, show (D : ℤ) * (β * β) = ∑ j ∈ range D, (β * β : ℤ) by rw [sum_const, card_range, nsmul_eq_mul], ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [dg_cast hX.bd hm hj, dg_cast hY.bd hm' (by omega : D - 1 - j < D), hv _ (by omega), show D - 1 - (D - 1 - j) = j by omega]; ring

#print axioms pair_eq
#print axioms dotL_rep
end FCP.DigitArrays
