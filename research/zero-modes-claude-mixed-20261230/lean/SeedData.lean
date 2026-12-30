import SeedArrays

/-! LOCAL CANDIDATE, not qualified. The seven stored arrays of the literal seed.

Digits of 112 bits with offset `2^56`. The command `seed_data` writes the arrays as natural number literals, once whole
(`X0 … X6`) and once in chunks (`C0 … C6`); it is not trusted: `whole` compares the two, `seed_digits`, `seed_small`
bound the digits, `seed_dots` and `seed_cross` are the two totals `8072064` that identify the arrays with the seed
(`seed_EV`). -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.DigitArrays
open Finset
/-! ### Decoding -/
def dcd (W β X j : ℕ) : ℤ := Int.sub (Int.ofNat (Nat.mod (Nat.shiftRight X (Nat.mul W j)) (Nat.pow 2 W))) (Int.ofNat β)
/-- All digits are below `2^(B+1)`. -/
def small (W D B X : ℕ) : Bool := Nat.beq (Nat.land X (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ B)) 1) (rp W D))) X && Nat.ble (Nat.succ X) (p2 (Nat.mul W D))

theorem digits {W : ℕ} (hW : 0 < W) : ∀ (D X : ℕ), X < 2 ^ (W * D) → X = ∑ j ∈ range D, ((X >>> (W * j)) % 2 ^ W) * 2 ^ (W * j)
  | 0, X, h => by rw [mul_zero, pow_zero] at h; rw [range_zero, sum_empty]; omega
  | D + 1, X, h => by
    have hl : X / 2 ^ W < 2 ^ (W * D) := Nat.div_lt_of_lt_mul (h.trans_eq (by rw [← pow_add]; ring_nf))
    have ih := digits hW D (X / 2 ^ W) hl
    rw [sum_range_succ', mul_zero, Nat.shiftRight_zero, pow_zero, mul_one]
    have e (j) : X >>> (W * (j + 1)) = (X / 2 ^ W) >>> (W * j) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]; ring_nf
    have p (j) : 2 ^ (W * (j + 1)) = 2 ^ (W * j) * 2 ^ W := by rw [← pow_add]; ring_nf
    simp only [e, p, ← mul_assoc]
    rw [← sum_mul, ← ih]; exact (Nat.div_add_mod' X (2 ^ W)).symm

theorem dec_rep {W D B X : ℕ} (hW : 0 < W) (hB : B + 2 ≤ W) (h : small W D B X = true) : Rep W D (2 ^ B) (2 ^ B) (dcd W (2 ^ B) X) X := by
  unfold small at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have e := digits hW D X ((Nat.le_of_ble_eq_true h2).trans_eq (p2_eq _))
  have hd : ∀ j, (X >>> (W * j)) % 2 ^ W < 2 ^ W := fun j => Nat.mod_lt _ (Nat.two_pow_pos W)
  have hc : ∀ i : ℕ, (fun _ : ℕ => 2 ^ (B + 1) - 1) i < 2 ^ W := fun _ => by
    have : 2 ^ (B + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.two_pow_pos (B + 1)
    change 2 ^ (B + 1) - 1 < 2 ^ W; omega
  have k := Nat.eq_of_beq_eq_true h1
  change Nat.land X ((2 ^ (B + 1) - 1) * rp W D) = X at k
  have eM : (2 ^ (B + 1) - 1) * rp W D = ∑ i ∈ range D, (fun _ : ℕ => 2 ^ (B + 1) - 1) i * 2 ^ (W * i) := by rw [rp_eq hW, mul_sum]
  have k' : Nat.land (∑ j ∈ range D, ((X >>> (W * j)) % 2 ^ W) * 2 ^ (W * j)) (∑ i ∈ range D, (fun _ : ℕ => 2 ^ (B + 1) - 1) i * 2 ^ (W * i)) = ∑ j ∈ range D, ((X >>> (W * j)) % 2 ^ W) * 2 ^ (W * j) := by
    rw [← e, ← eM]; exact k
  rw [land_dig hW hd hc] at k'
  constructor
  · intro j hj
    have r := dig_inj hW (fun j => Nat.and_lt_two_pow _ (hc j)) hd k' hj
    rw [Nat.and_two_pow_sub_one_eq_mod] at r
    have l := Nat.mod_lt ((X >>> (W * j)) % 2 ^ W) (Nat.two_pow_pos (B + 1))
    rw [r] at l
    change |(((X >>> (W * j)) % 2 ^ W : ℕ) : ℤ) - (2 ^ B : ℕ)| ≤ _
    generalize (X >>> (W * j)) % 2 ^ W = d at *
    have l' : (d : ℤ) < 2 ^ B * 2 := by rw [← pow_succ]; exact_mod_cast l
    have l0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
    rw [abs_le]; push_cast; constructor <;> linarith
  · nth_rw 1 [e]; push_cast
    refine sum_congr rfl fun j _ => ?_
    change _ = ((((X >>> (W * j)) % 2 ^ W : ℕ) : ℤ) - (2 ^ B : ℕ) + (2 ^ B : ℕ)) * _
    push_cast; ring

/-- Assembly of chunks of `L` bits. -/
def asm (L : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => Nat.add (Nat.shiftLeft (asm L cs) L) c
theorem asm_bit {L : ℕ} (hL : 0 < L) : ∀ (cs : List ℕ), (∀ c ∈ cs, c < 2 ^ L) → ∀ i, (asm L cs).testBit i = (cs.getD (i / L) 0).testBit (i % L)
  | [], _, i => by simp [asm]
  | c :: cs, h, i => by
    have ih := asm_bit hL cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    change Nat.testBit ((asm L cs) <<< L + c) i = _
    rw [Nat.shiftLeft_eq, mul_comm, Nat.testBit_two_pow_mul_add _ (h c List.mem_cons_self)]
    by_cases hi : i < L
    · rw [ite_eq_left hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; rfl
    · have hi := not_lt.mp hi
      rw [ite_eq_right (not_lt.mpr hi), ih, Nat.div_eq_sub_div hL hi, Nat.mod_eq_sub_mod hi]; rfl
/-- One digit of a list of chunks of `m` digits. -/
def chd (W β m : ℕ) (cs : List ℕ) (j : ℕ) : ℤ :=
  Int.sub (Int.ofNat (Nat.mod (Nat.shiftRight (cs.getD (Nat.div j m) 0) (Nat.mul W (Nat.mod j m))) (Nat.pow 2 W))) (Int.ofNat β)
theorem chd_eq {W β m : ℕ} (hW : 0 < W) (hm : 0 < m) {cs : List ℕ} (h : ∀ c ∈ cs, c < 2 ^ (W * m)) (j : ℕ) : chd W β m cs j = dcd W β (asm (W * m) cs) j := by
  have : Nat.mod (Nat.shiftRight (cs.getD (Nat.div j m) 0) (Nat.mul W (Nat.mod j m))) (Nat.pow 2 W) = Nat.mod (Nat.shiftRight (asm (W * m) cs) (Nat.mul W j)) (Nat.pow 2 W) := by
    apply Nat.eq_of_testBit_eq
    intro i
    change Nat.testBit ((_ >>> _) % 2 ^ W) i = Nat.testBit ((_ >>> _) % 2 ^ W) i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, asm_bit (Nat.mul_pos hW hm) cs h]
    by_cases hi : i < W
    · have q : W * j + i = W * m * (j / m) + (W * (j % m) + i) := by
        have := Nat.div_add_mod j m
        calc W * j + i = W * (m * (j / m) + j % m) + i := by rw [this]
          _ = _ := by ring
      have l : W * (j % m) + i < W * m := by
        have := Nat.mod_lt j hm
        calc _ < W * (j % m) + W := by omega
          _ = W * (j % m + 1) := by ring
          _ ≤ W * m := Nat.mul_le_mul_left _ this
      change (decide (i < W) && Nat.testBit (cs.getD (j / m) 0) (W * (j % m) + i)) = (decide (i < W) && Nat.testBit (cs.getD ((W * j + i) / (W * m)) 0) ((W * j + i) % (W * m)))
      rw [q, Nat.mul_add_div (Nat.mul_pos hW hm), Nat.div_eq_of_lt l, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt l]
    · simp [hi]
  unfold chd dcd; rw [this]
end FCP.DigitArrays

namespace FCP.BlockArrays
open FCP.DigitArrays FCP.TensorTree FCP.SeedTensor
open Finset

abbrev W : ℕ := 112
abbrev B : ℕ := 56

/-- Leaves of a tree with their positions. -/
def leaves (g : ℤ) : List ℕ → ℕ → T → List (ℕ × ℤ) → List (ℕ × ℤ)
  | [], p, .l v, acc => (p, g * v) :: acc
  | d :: ds, p, .n a b c, acc => leaves g ds p a (leaves g ds (p + d) b (leaves g ds (p + 2 * d) c acc))
  | _, _, _, acc => acc
def leavesS (S : Sec) : ℕ × List (ℕ × ℤ) :=
  let N := nn (bk S)
  (bk S, leaves S.g (S.as.map fun a => sd N (pat S) a.1) (base N (pat S) + ((List.finRange 8).map fun j => rks (S.z j) * sd N (pat S) j).sum) S.t [])

open Lean Elab Command Meta in
/-- Writes `X0 … X6 : ℕ` and `C0 … C6 : List ℕ`. -/
elab "seed_data" : command => liftTermElabM do
  let ns ← getCurrNamespace
  let all := sectors.map leavesS
  let nat := mkConst ``Nat
  let list (xs : List Expr) : Expr := xs.foldr (mkApp3 (mkConst ``List.cons [.zero]) nat) (mkApp (mkConst ``List.nil [.zero]) nat)
  for k in [0:7] do
    let N := nn k
    let m := N * N
    let mut a : Array Int := Array.replicate (m * m) (0 : Int)
    for (k', L) in all do
      if k' = k then for (p, v) in L do a := a.set! p (a[p]! + v)
    let mut cs : List Nat := []
    for h in [0:m] do
      let mut c : Nat := 0
      for i in [0:m] do
        c := (c <<< W) + (a[h * m + (m - 1 - i)]! + (2 ^ B : Nat)).toNat
      cs := c :: cs
    cs := cs.reverse
    let mut X : Nat := 0
    for c in cs.reverse do X := (X <<< (W * m)) + c
    addDecl <| .defnDecl { name := ns ++ Name.mkSimple s!"X{k}", levelParams := [], type := nat, value := mkRawNatLit X, hints := .abbrev, safety := .safe }
    addDecl <| .defnDecl { name := ns ++ Name.mkSimple s!"C{k}", levelParams := [], type := mkApp (mkConst ``List [.zero]) nat, value := list (cs.map mkRawNatLit), hints := .abbrev, safety := .safe }

seed_data
noncomputable section
def XX : ℕ → ℕ | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | 5 => X5 | 6 => X6 | _ => 0
def CC : ℕ → List ℕ | 0 => C0 | 1 => C1 | 2 => C2 | 3 => C3 | 4 => C4 | 5 => C5 | 6 => C6 | _ => []
def small7 (k : ℕ) : Bool := small W (DD (nn k)) B (XX k)
def whole7 (k : ℕ) : Bool := Nat.beq (asm (Nat.mul W (Nat.mul (nn k) (nn k))) (CC k)) (XX k) && (CC k).all fun c => Nat.ble (Nat.succ c) (Nat.pow 2 (Nat.mul W (Nat.mul (nn k) (nn k))))
/-- The seed, as integer arrays. -/
def seedV (k j : ℕ) : ℤ := dcd W (2 ^ B) (XX k) j
def look (k j : ℕ) : ℤ := chd W (Nat.pow 2 B) (Nat.mul (nn k) (nn k)) (CC k) j

theorem seed_small : ∀ k < 7, small7 k = true := by decide +kernel
theorem whole : ∀ k < 7, whole7 k = true := by decide +kernel
def tight7 (k : ℕ) : Bool := tight W (DD (nn k)) B 7 (XX k)
theorem seed_tight : ∀ k < 7, tight7 k = true := by decide +kernel
theorem seed_cross' : (sectors.map (crS look)).sum = 8072064 := by decide +kernel

theorem par : Par W (2 ^ B) := ⟨by decide, by decide⟩
/-- **The stored arrays.** -/
theorem seed_rep {k : ℕ} (hk : k < 7) : Rep W (DD (nn k)) (2 ^ B) (2 ^ 7) (seedV k) (XX k) :=
  tight_rep par (dec_rep (by decide) (by decide) (seed_small k hk)) le_rfl (by decide) (by decide) (seed_tight k hk)

end
#print axioms seed_cross'
#print axioms seed_rep
end FCP.BlockArrays
