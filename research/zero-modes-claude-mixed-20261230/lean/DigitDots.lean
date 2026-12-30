import DigitArrays

/-! LOCAL CANDIDATE, not qualified. Bounds, reversal and inner products for stored integer arrays.

* `tight_rep`: one addition and one mask certify `|v j| ≤ 2^e` for all positions;
* `rev_rep`: reversal of four base-`N` digits;
* `dot_rep`: `Σ_j u j · v j` is read from one digit of one product of big numbers;
* `level_sum`, `sumV_sum`: `Σ_j v j · K e_j` is again an array when `K` acts on one digit at a time. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace FCP.DigitArrays
open Finset

/-! ### Reading digits -/
theorem dig_get {W : ℕ} (hW : 0 < W) {d : ℕ → ℕ} (hd : ∀ j, d j < 2 ^ W) {D n : ℕ} (hn : n < D) :
    Nat.mod (Nat.shiftRight (∑ j ∈ range D, d j * 2 ^ (W * j)) (W * n)) (2 ^ W) = d n := by
  apply Nat.eq_of_testBit_eq
  intro i
  change Nat.testBit ((_ >>> _) % _) i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, tb hW hd]
  by_cases hi : i < W
  · rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]; simp [hi, hn]
  · rw [Nat.testBit_lt_two_pow ((hd n).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.not_lt.mp hi)))]; simp [hi]
theorem dig_inj {W : ℕ} (hW : 0 < W) {d d' : ℕ → ℕ} (hd : ∀ j, d j < 2 ^ W) (hd' : ∀ j, d' j < 2 ^ W) {D : ℕ}
    (e : ∑ j ∈ range D, d j * 2 ^ (W * j) = ∑ j ∈ range D, d' j * 2 ^ (W * j)) {n : ℕ} (hn : n < D) : d n = d' n := by
  rw [← dig_get hW hd hn, e, dig_get hW hd' hn]
theorem land_dig {W : ℕ} (hW : 0 < W) {d d' : ℕ → ℕ} (hd : ∀ j, d j < 2 ^ W) (hd' : ∀ j, d' j < 2 ^ W) (D : ℕ) :
    Nat.land (∑ j ∈ range D, d j * 2 ^ (W * j)) (∑ j ∈ range D, d' j * 2 ^ (W * j)) = ∑ j ∈ range D, (d j &&& d' j) * 2 ^ (W * j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change Nat.testBit (_ &&& _) i = _
  rw [Nat.testBit_and, tb hW hd, tb hW hd', tb hW fun j => Nat.and_lt_two_pow _ (hd' j), Nat.testBit_and]
  cases decide (i / W < D) <;> simp

/-! ### A certified bound -/
/-- `2^B` is the offset, `2^e` the new bound. -/
def tight (W D B e X : ℕ) : Bool :=
  let R := rp W D
  let Z := Nat.add X (Nat.mul (Nat.pow 2 e) R)
  Nat.beq Z (Nat.add (Nat.land Z (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ e)) 1) R)) (Nat.mul (Nat.pow 2 B) R))

theorem tight_rep {W D B e m : ℕ} {v : ℕ → ℤ} {X : ℕ} (P : Par W (2 ^ B)) (h : Rep W D (2 ^ B) m v X) (hm : m ≤ 2 ^ B) (he : e < B) (hW : B + 2 ≤ W)
    (c : tight W D B e X = true) : Rep W D (2 ^ B) (2 ^ e) v X := by
  refine ⟨fun j hj => ?_, h.eq⟩
  have p1 : 2 ^ e + 2 * 2 ^ B < 2 ^ W := by
    have a : 2 ^ e < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) he
    have b : 2 ^ (B + 2) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    rw [pow_add] at b; omega
  have p2 : 2 ^ (e + 1) - 1 < 2 ^ W := by
    have : 2 ^ (e + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.two_pow_pos (e + 1); omega
  have p3 : 2 ^ B + 2 ^ (e + 1) ≤ 2 ^ W := by
    have : 2 ^ (e + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) he
    have b : 2 ^ (B + 2) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    rw [pow_add] at b; omega
  let d := fun i => if i < D then dg D (2 ^ B) v i + 2 ^ e else 0
  have d2 (i) : dg D (2 ^ B) v i ≤ 2 * 2 ^ B := by
    by_cases hi : i < D
    · have a := dg_cast h.bd hm hi
      have b := (abs_le.mp (h.bd i hi)).2
      have : (m : ℤ) ≤ (2 ^ B : ℕ) := by exact_mod_cast hm
      have : (dg D (2 ^ B) v i : ℤ) ≤ ((2 * 2 ^ B : ℕ) : ℤ) := by rw [a]; push_cast at *; linarith
      exact_mod_cast this
    · unfold dg; rw [ite_eq_right hi]; omega
  have hd : ∀ i, d i < 2 ^ W := fun i => by
    dsimp only [d]; have := d2 i; split_ifs <;> omega
  have hc : ∀ i : ℕ, (fun _ : ℕ => 2 ^ (e + 1) - 1) i < 2 ^ W := fun _ => p2
  have eZ : X + 2 ^ e * rp W D = ∑ i ∈ range D, d i * 2 ^ (W * i) := by
    rw [rep_nat h hm, rp_eq P.pos, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => by dsimp only [d]; rw [ite_eq_left (mem_range.mp hi), add_mul]
  have eM : (2 ^ (e + 1) - 1) * rp W D = ∑ i ∈ range D, (fun _ : ℕ => 2 ^ (e + 1) - 1) i * 2 ^ (W * i) := by rw [rp_eq P.pos, mul_sum]
  have k := Nat.eq_of_beq_eq_true c
  change X + 2 ^ e * rp W D = Nat.land (X + 2 ^ e * rp W D) ((2 ^ (e + 1) - 1) * rp W D) + 2 ^ B * rp W D at k
  rw [eZ, eM, land_dig P.pos hd hc, rp_eq P.pos, mul_sum, ← sum_add_distrib] at k
  simp only [← add_mul] at k
  have r := dig_inj P.pos hd (d' := fun i => (d i &&& (2 ^ (e + 1) - 1)) + 2 ^ B) (fun i => by
    rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.mod_lt (d i) (Nat.two_pow_pos (e + 1)); omega) k hj
  rw [Nat.and_two_pow_sub_one_eq_mod] at r
  have l := Nat.mod_lt (d j) (Nat.two_pow_pos (e + 1))
  have q : (d j : ℤ) = v j + 2 ^ B + 2 ^ e := by
    dsimp only [d]; rw [ite_eq_left hj]; push_cast; rw [dg_cast h.bd hm hj]; push_cast; ring
  have r' : (d j : ℤ) = (d j % 2 ^ (e + 1) : ℕ) + 2 ^ B := by exact_mod_cast r
  have l' : ((d j % 2 ^ (e + 1) : ℕ) : ℤ) < 2 ^ e * 2 := by rw [← pow_succ]; exact_mod_cast l
  have l0 : (0 : ℤ) ≤ (d j % 2 ^ (e + 1) : ℕ) := Int.natCast_nonneg _
  rw [abs_le]; push_cast; constructor <;> linarith

/-- Change of the offset. -/
def re (W D β β' X : ℕ) : ℕ := Nat.sub X (Nat.mul (Nat.sub β β') (rp W D))
theorem re_rep {W D β β' m : ℕ} {v : ℕ → ℤ} {X : ℕ} (hW : 0 < W) (h : Rep W D β m v X) (hm : m ≤ β') (hb : β' ≤ β) : Rep W D β' m v (re W D β β' X) := by
  refine ⟨h.bd, ?_⟩
  have e : (X : ℤ) - ((β - β' : ℕ) : ℤ) * (rp W D : ℕ) = ∑ j ∈ range D, (v j + β') * 2 ^ (W * j) := by
    rw [h.eq, rp_eq hW, Nat.cast_sub hb]; push_cast; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  have p : 0 ≤ ∑ j ∈ range D, (v j + β') * (2 : ℤ) ^ (W * j) := sum_nonneg fun j hj => by
    have := (abs_le.mp (h.bd j (mem_range.mp hj))).1
    have : (m : ℤ) ≤ β' := by exact_mod_cast hm
    exact mul_nonneg (by linarith) (by positivity)
  rw [← e] at p ⊢
  change ((X - (β - β') * rp W D : ℕ) : ℤ) = _
  rw [Nat.cast_sub (by have : (((β - β') * rp W D : ℕ) : ℤ) ≤ X := by push_cast at p ⊢; linarith
                       exact_mod_cast this)]
  push_cast; ring

/-! ### Inner products -/
theorem mod_sum {W : ℕ} (hW : 0 < W) {d : ℕ → ℕ} {D : ℕ} (h : ∑ j ∈ range D, d j < 2 ^ W - 1) : Nat.mod (∑ j ∈ range D, d j * 2 ^ (W * j)) (2 ^ W - 1) = ∑ j ∈ range D, d j := by
  have o : 2 ^ W ≡ 1 [MOD 2 ^ W - 1] := by
    have := Nat.two_pow_pos W
    have : 2 ^ W = (2 ^ W - 1) + 1 := by omega
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _) |>.symm
  have e : ∑ j ∈ range D, d j * 2 ^ (W * j) ≡ ∑ j ∈ range D, d j [MOD 2 ^ W - 1] := by
    clear h
    induction D with
    | zero => rfl
    | succ D ih =>
      rw [sum_range_succ, sum_range_succ]
      refine ih.add ?_
      have := (o.pow D).mul_left (d D)
      rwa [one_pow, mul_one, ← pow_mul] at this
  exact (show _ % _ = _ from e).trans (Nat.mod_eq_of_lt h)

theorem conv {B D : ℕ} (x y : ℕ → ℕ) (hx : ∀ j, D ≤ j → x j = 0) (hy : ∀ j, D ≤ j → y j = 0) :
    (∑ j ∈ range D, x j * B ^ j) * ∑ j ∈ range D, y j * B ^ j = ∑ n ∈ range (2 * D), (∑ p ∈ antidiagonal n, x p.1 * y p.2) * B ^ n := by
  rw [sum_mul_sum, ← sum_product' (f := fun i j => x i * B ^ i * (y j * B ^ j))]
  simp only [sum_mul]
  rw [sum_sigma' (range (2 * D)) (fun n => antidiagonal n) fun n p => x p.1 * y p.2 * B ^ n]
  symm
  refine sum_bij_ne_zero (fun q _ _ => q.2) (fun q hq h => ?_) (fun q hq _ r hr _ e => ?_) (fun p hp h => ?_) (fun q hq _ => ?_)
  · have a : x q.2.1 ≠ 0 := fun z => h (by rw [z]; simp)
    have b : y q.2.2 ≠ 0 := fun z => h (by rw [z]; simp)
    exact mem_product.mpr ⟨mem_range.mpr (not_le.mp fun l => a (hx _ l)), mem_range.mpr (not_le.mp fun l => b (hy _ l))⟩
  · have a := mem_antidiagonal.mp (mem_sigma.mp hq).2
    have b := mem_antidiagonal.mp (mem_sigma.mp hr).2
    exact Sigma.ext (by rw [← a, ← b, e]) (heq_of_eq e)
  · obtain ⟨a, b⟩ := mem_product.mp hp
    refine ⟨⟨p.1 + p.2, p⟩, mem_sigma.mpr ⟨mem_range.mpr ?_, mem_antidiagonal.mpr rfl⟩, ?_, rfl⟩
    · have := mem_range.mp a; have := mem_range.mp b; dsimp only; omega
    · dsimp only; intro z; apply h; rw [← z, pow_add]; ring
  · rw [← mem_antidiagonal.mp (mem_sigma.mp hq).2, pow_add]; ring

/-- `Σ_j u j v j` from the array of `u` and the reversed array of `v`. -/
def dotN (W D β X Y : ℕ) : ℤ :=
  Int.sub (Int.ofNat (Nat.add (Nat.mod (Nat.shiftRight (Nat.mul X Y) (Nat.mul W (Nat.pred D))) (Nat.pow 2 W)) (Nat.mul D (Nat.mul β β))))
    (Int.ofNat (Nat.mul β (Nat.add (Nat.mod X (Nat.sub (Nat.pow 2 W) 1)) (Nat.mod Y (Nat.sub (Nat.pow 2 W) 1)))))

theorem dot_rep {W D β m m' : ℕ} {u v v' : ℕ → ℤ} {X Y : ℕ} (P : Par W β) (hD : 0 < D) (hX : Rep W D β m u X) (hY : Rep W D β m' v' Y) (hm : m ≤ β) (hm' : m' ≤ β)
    (hv : ∀ j < D, v' j = v (D - 1 - j)) (hb : D * (2 * β * (2 * β + 1)) + 1 < 2 ^ W) : ∑ j ∈ range D, u j * v j = dotN W D β X Y := by
  have q {m : ℕ} {w : ℕ → ℤ} {X : ℕ} (h : Rep W D β m w X) (hm : m ≤ β) (i) : dg D β w i ≤ 2 * β := by
    by_cases hi : i < D
    · have a := dg_cast h.bd hm hi
      have b := (abs_le.mp (h.bd i hi)).2
      have : (m : ℤ) ≤ β := by exact_mod_cast hm
      have : (dg D β w i : ℤ) ≤ ((2 * β : ℕ) : ℤ) := by rw [a]; push_cast; linarith
      exact_mod_cast this
    · unfold dg; rw [ite_eq_right hi]; omega
  have z (w : ℕ → ℤ) (i) (hi : D ≤ i) : dg D β w i = 0 := by unfold dg; rw [ite_eq_right (not_lt.mpr hi)]
  have hs {m : ℕ} {w : ℕ → ℤ} {X : ℕ} (h : Rep W D β m w X) (hm : m ≤ β) : ∑ j ∈ range D, dg D β w j < 2 ^ W - 1 := by
    have : ∑ j ∈ range D, dg D β w j ≤ D * (2 * β) := by
      refine (sum_le_card_nsmul _ _ _ fun j _ => q h hm j).trans ?_
      rw [card_range, smul_eq_mul]
    have : D * (2 * β) ≤ D * (2 * β * (2 * β + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
    omega
  have eX := rep_nat hX hm
  have eY := rep_nat hY hm'
  let c := fun n => ∑ p ∈ antidiagonal n, dg D β u p.1 * dg D β v' p.2
  have cb : ∀ n, c n < 2 ^ W := fun n => by
    have a : c n ≤ ∑ i ∈ range (n + 1), dg D β u i * (2 * β) := by
      dsimp only [c]; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => dg D β u i * dg D β v' j)]
      exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (q hY hm' _)
    have b : ∑ i ∈ range (n + 1), dg D β u i * (2 * β) ≤ ∑ i ∈ range D, dg D β u i * (2 * β) := by
      rw [← sum_filter_add_sum_filter_not (range (n + 1)) (fun i => i < D), sum_eq_zero (s := filter (fun i => ¬ i < D) _) fun i hi => by rw [z u i (not_lt.mp (mem_filter.mp hi).2), zero_mul], add_zero]
      exact sum_le_sum_of_subset fun i hi => mem_range.mpr (mem_filter.mp hi).2
    have d : ∑ i ∈ range D, dg D β u i * (2 * β) ≤ D * (2 * β * (2 * β + 1)) := by
      refine (sum_le_card_nsmul _ _ (2 * β * (2 * β)) fun i _ => Nat.mul_le_mul_right _ (q hX hm i)).trans ?_
      rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    omega
  have pr : X * Y = ∑ n ∈ range (2 * D), c n * 2 ^ (W * n) := by
    rw [eX, eY]; simp only [pow_mul]; exact conv _ _ (z u) (z v')
  have g : Nat.mod (Nat.shiftRight (X * Y) (W * (D - 1))) (2 ^ W) = ∑ j ∈ range D, dg D β u j * dg D β v' (D - 1 - j) := by
    rw [pr, dig_get P.pos cb (by omega)]
    dsimp only [c]; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => dg D β u i * dg D β v' j)]
    rw [show (D - 1).succ = D by omega]
  have sX : Nat.mod X (2 ^ W - 1) = ∑ j ∈ range D, dg D β u j := by rw [eX]; exact mod_sum P.pos (hs hX hm)
  have sY : Nat.mod Y (2 ^ W - 1) = ∑ j ∈ range D, dg D β v' (D - 1 - j) := by rw [eY, mod_sum P.pos (hs hY hm'), sum_range_reflect]
  have k : dotN W D β X Y = ((Nat.mod (Nat.shiftRight (X * Y) (W * (D - 1))) (2 ^ W) + D * (β * β) : ℕ) : ℤ) - ((β * (Nat.mod X (2 ^ W - 1) + Nat.mod Y (2 ^ W - 1)) : ℕ) : ℤ) := rfl
  rw [k, g, sX, sY, ← sum_add_distrib]
  push_cast
  rw [mul_sum, show (D : ℤ) * (β * β) = ∑ j ∈ range D, (β * β : ℤ) by rw [sum_const, card_range, nsmul_eq_mul], ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [dg_cast hX.bd hm hj, dg_cast hY.bd hm' (by omega : D - 1 - j < D), hv _ (by omega), show D - 1 - (D - 1 - j) = j by omega]; ring

/-! ### Reversal -/
def rv (N : ℕ) : Mat := (List.range N).map fun r => [(Nat.sub (Nat.pred N) r, 1)]
/-- Complement of the digit of stride `s`. -/
def fd (N s j : ℕ) : ℕ := j - j / s % N * s + (N - 1 - j / s % N) * s
theorem lv_rv {N s : ℕ} (hN : 0 < N) (v : ℕ → ℤ) (j : ℕ) : lv (rv N) N s v j = v (fd N s j) := by
  have h := Nat.mod_lt (j / s) hN
  unfold lv rv
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact h), List.getElem_map, List.getElem_range]
  unfold rowV fd
  rw [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, one_mul]; rfl
/-- The digits below stride `s` are complemented. -/
theorem fd_step {N s j i : ℕ} (hN : 0 < N) (hs : 0 < s) (hi : i = s * (j / s) + (s - 1 - j % s)) : fd N s i = s * N * (j / (s * N)) + (s * N - 1 - j % (s * N)) := by
  have l := Nat.mod_lt j hs
  have q : i / s = j / s := by rw [hi, Nat.mul_add_div hs, Nat.div_eq_of_lt (show s - 1 - j % s < s by omega), add_zero]
  have l' := Nat.mod_lt (j / s) hN
  have e : j % (s * N) = j % s + s * (j / s % N) := Nat.mod_mul
  have f : j / (s * N) = j / s / N := (Nat.div_div_eq_div_mul _ _ _).symm
  have g := Nat.div_add_mod (j / s) N
  unfold fd
  rw [q, e, f, hi]
  generalize j / s % N = d at *
  generalize j / s / N = h at *
  generalize j % s = r at *
  rw [← g]
  obtain ⟨c, rfl⟩ : ∃ c, N = d + 1 + c := ⟨N - d - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = r + 1 + t := ⟨s - r - 1, by omega⟩
  have a1 : d + 1 + c - 1 - d = c := by omega
  have a2 : r + 1 + t - 1 - r = t := by omega
  have a3 : (r + 1 + t) * (d + 1 + c) - 1 - (r + (r + 1 + t) * d) = t + (r + 1 + t) * c := by
    have : (r + 1 + t) * (d + 1 + c) = 1 + (r + (r + 1 + t) * d) + (t + (r + 1 + t) * c) := by ring
    omega
  have a4 : (r + 1 + t) * ((d + 1 + c) * h + d) + t - d * (r + 1 + t) = (r + 1 + t) * ((d + 1 + c) * h) + t := by
    have : (r + 1 + t) * ((d + 1 + c) * h + d) + t = (r + 1 + t) * ((d + 1 + c) * h) + t + d * (r + 1 + t) := by ring
    omega
  rw [a1, a2, a3, a4]; ring

theorem rev_four {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j < 1 * N * N * N * N) :
    fd N (1 * N * N * N) (fd N (1 * N * N) (fd N (1 * N) (fd N 1 j))) = 1 * N * N * N * N - 1 - j := by
  have h1 := fd_step (j := j) (i := j) hN one_pos (by rw [Nat.div_one, Nat.mod_one]; omega)
  have h2 := fd_step hN (by positivity) h1
  have h3 := fd_step hN (by positivity) h2
  have h4 := fd_step hN (by positivity) h3
  rw [h4, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, mul_zero, zero_add]

/-- One level operator as a list. -/
def one' (s : ℕ) (M : Mat) : List (ℕ × Mat) := [(s, M)]
def revN (W N β X : ℕ) : ℕ :=
  let D := 1 * N * N * N * N
  opN W D N β (one' 1 (rv N)) (opN W D N β (one' (1 * N) (rv N)) (opN W D N β (one' (1 * N * N) (rv N)) (opN W D N β (one' (1 * N * N * N) (rv N)) X)))

theorem mw_rv (N : ℕ) : mw (rv N) ≤ 1 := by
  unfold mw rv
  rw [List.map_map]
  generalize List.range N = L
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih => exact max_le (le_refl _) ih
theorem rv_ok {D N s h : ℕ} (hs : 0 < s) (hN : 0 < N) (e : D = s * N * h) : okL D N (one' s (rv N)) := by
  intro q hq
  rw [List.mem_singleton.mp hq]
  refine ⟨hs, ⟨h, e⟩, by unfold rv; rw [List.length_map, List.length_range], fun row hr p hp => ?_⟩
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_singleton.mp hp]
  change N - 1 - r < N; omega

theorem rev_rep {W N β m : ℕ} (P : Par W β) (hN : 0 < N) {v : ℕ → ℤ} {X : ℕ} (h : Rep W (1 * N * N * N * N) β m v X) (hm : m ≤ β) :
    ∃ v', Rep W (1 * N * N * N * N) β m v' (revN W N β X) ∧ ∀ j < 1 * N * N * N * N, v' j = v (1 * N * N * N * N - 1 - j) := by
  have st {s g : ℕ} (hs : 0 < s) (e : 1 * N * N * N * N = s * N * g) {v : ℕ → ℤ} {X : ℕ} (h : Rep W (1 * N * N * N * N) β m v X) :
      Rep W (1 * N * N * N * N) β m (fun j => v (fd N s j)) (opN W (1 * N * N * N * N) N β (one' s (rv N)) X) := by
    refine rep_congr (op_rep P hN h hm (rv_ok hs hN e) (m' := m) ?_ hm) fun j _ => ?_
    · have : wtL (one' s (rv N)) = mw (rv N) := by unfold wtL one'; rw [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
      rw [this]; exact (Nat.mul_le_mul_right _ (mw_rv N)).trans_eq (one_mul _)
    · unfold sumV one'; rw [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]; exact (lv_rv hN v j).symm
  refine ⟨_, st one_pos (g := N * N * N) (by ring) (st (by positivity) (g := N * N) (by ring) (st (by positivity) (g := N) (by ring) (st (by positivity) (g := 1) (by ring) h))), fun j hj => ?_⟩
  exact congrArg v (rev_four hN hj)

/-! ### Operators on expansions -/
/-- Entry of a sparse matrix. -/
def ent (M : Mat) (r q : ℕ) : ℤ := rowV (M.getD r []) fun q' => if q' = q then 1 else 0
theorem rowV_ent (N : ℕ) (x : ℕ → ℤ) : ∀ row : List (ℕ × ℤ), (∀ q ∈ row, q.1 < N) → rowV row x = ∑ q ∈ range N, rowV row (fun q' => if q' = q then 1 else 0) * x q
  | [], _ => by simp [rowV]
  | (q, c) :: r, h => by
    have e (x : ℕ → ℤ) : rowV ((q, c) :: r) x = c * x q + rowV r x := by unfold rowV; rw [List.map_cons, List.sum_cons]
    simp only [e, add_mul, sum_add_distrib]
    rw [← rowV_ent N x r fun p hp => h p (List.mem_cons_of_mem _ hp)]
    congr 1
    rw [sum_eq_single q (fun q' _ hq => by rw [ite_eq_right (Ne.symm hq), mul_zero, zero_mul]) (fun hq => absurd (mem_range.mpr (h _ List.mem_cons_self)) hq), ite_eq_left rfl, mul_one]

section Expansion
variable {A : Type*} [AddCommGroup A] [Module ℂ A]
/-- `Σ_{j<D} v j e_j`. -/
noncomputable def ex (e : ℕ → A) (D : ℕ) (v : ℕ → ℤ) : A := ∑ j ∈ range D, (v j : ℂ) • e j

/-- **One digit**: the array of `Σ_j v j Σ_r M_{r, digit j} e(j with digit r)`. -/
theorem level_sum {N s h : ℕ} (hN : 0 < N) (hs : 0 < s) {M : Mat} (hl : M.length = N) (hM : ∀ row ∈ M, ∀ q ∈ row, q.1 < N) (e : ℕ → A) (v : ℕ → ℤ) :
    ∑ j ∈ range (s * N * h), (v j : ℂ) • ∑ r ∈ range N, (ent M r (j / s % N) : ℂ) • e (j - j / s % N * s + r * s) = ex e (s * N * h) (lv M N s v) := by
  unfold ex
  rw [split N s h hN hs, split N s h hN hs]
  refine sum_congr rfl fun j hj => ?_
  have hz := (mem_filter.mp hj).2
  have a : ∀ q ∈ range N, (v (j + q * s) : ℂ) • ∑ r ∈ range N, (ent M r ((j + q * s) / s % N) : ℂ) • e (j + q * s - (j + q * s) / s % N * s + r * s) =
      ∑ r ∈ range N, ((ent M r q * v (j + q * s) : ℤ) : ℂ) • e (j + r * s) := fun q hq => by
    obtain ⟨x, y⟩ := dig_shift hs (mem_range.mp hq) hz
    rw [x, smul_sum]; simp only [y]
    exact sum_congr rfl fun r _ => by rw [smul_smul]; push_cast; rw [mul_comm]
  rw [sum_congr rfl a, sum_comm]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨x, y⟩ := dig_shift hs (mem_range.mp hr) hz
  rw [← sum_smul]
  unfold lv
  rw [x]; simp only [y]
  rw [rowV_ent N _ _ (fun q hq => ?_)]
  · push_cast; rfl
  · have : r < M.length := by rw [hl]; exact mem_range.mp hr
    rw [List.getD_eq_getElem _ _ this] at hq
    exact hM _ (List.getElem_mem this) q hq

theorem ex_add (e : ℕ → A) (D : ℕ) (v w : ℕ → ℤ) : ex e D (fun j => v j + w j) = ex e D v + ex e D w := by
  unfold ex; rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by push_cast; rw [add_smul]
theorem ex_smul (e : ℕ → A) (D : ℕ) (c : ℤ) (v : ℕ → ℤ) : ex e D (fun j => c * v j) = (c : ℂ) • ex e D v := by
  unfold ex; rw [smul_sum]; exact sum_congr rfl fun j _ => by push_cast; rw [mul_smul]
theorem ex_congr {e : ℕ → A} {D : ℕ} {v w : ℕ → ℤ} (h : ∀ j < D, v j = w j) : ex e D v = ex e D w :=
  sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]

/-- **All digits.** -/
theorem sumV_sum {D N : ℕ} (hN : 0 < N) (e : ℕ → A) (v : ℕ → ℤ) : ∀ L : List (ℕ × Mat), okL D N L →
    ∑ j ∈ range D, (v j : ℂ) • (L.map fun p => ∑ r ∈ range N, (ent p.2 r (j / p.1 % N) : ℂ) • e (j - j / p.1 % N * p.1 + r * p.1)).sum = ex e D (sumV N L v)
  | [], _ => by
    unfold ex sumV; simp
  | p :: L, h => by
    have ih := sumV_sum hN e v L fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨hs, ⟨g, hg⟩, hl, hM⟩ := h _ List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, smul_add, sum_add_distrib, ih]
    rw [hg, level_sum hN hs hl hM, ← ex_add]
    refine ex_congr fun j _ => ?_
    unfold sumV; rw [List.map_cons, List.sum_cons]
end Expansion

/-! ### Combinations of matrices -/
def scR (c : ℤ) (r : List (ℕ × ℤ)) : List (ℕ × ℤ) := r.map fun e => (e.1, Int.mul c e.2)
theorem rowV_append (r r' : List (ℕ × ℤ)) (x : ℕ → ℤ) : rowV (r ++ r') x = rowV r x + rowV r' x := by unfold rowV; rw [List.map_append, List.sum_append]
theorem rowV_sc (c : ℤ) (x : ℕ → ℤ) : ∀ r : List (ℕ × ℤ), rowV (scR c r) x = c * rowV r x
  | [] => by simp [rowV, scR]
  | (q, a) :: r => by
    have ih := rowV_sc c x r
    unfold rowV scR at ih ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    change c * a * x q + _ = _; ring

#print axioms tight_rep
#print axioms dot_rep
#print axioms rev_rep
#print axioms sumV_sum

end FCP.DigitArrays
