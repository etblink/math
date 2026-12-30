import SeedData

/-! LOCAL CANDIDATE, not qualified. The arrays of `SeedData` are the literal seed (`seed_EV`).

`dott` is the inner product of two stored arrays, the second one reversed; the seven squared lengths add up to `8072064`. -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace FCP.BlockArrays
open FCP.DigitArrays FCP.TensorTree FCP.SeedTensor
open Finset
noncomputable section

/-- Inner product of the arrays `X` and (reversed) `Y`, with values up to `2^e`, `2^e'` (`e' ≤ e`). -/
def dott (k e X Y : ℕ) : ℤ := dotN W (DD (nn k)) (2 ^ e) (re W (DD (nn k)) (2 ^ B) (2 ^ e) X) (re W (DD (nn k)) (2 ^ B) (2 ^ e) Y)
def rvv (k X : ℕ) : ℕ := revN W (nn k) (2 ^ B) X

theorem DD_pos : ∀ k < 7, 0 < DD (nn k) := by decide
theorem room {k e : ℕ} (hk : k < 7) (he : e ≤ 46) : DD (nn k) * (2 * 2 ^ e * (2 * 2 ^ e + 1)) + 1 < 2 ^ W := by
  have a : ∀ k < 7, DD (nn k) ≤ 160000 := by decide
  have b : 2 ^ e ≤ 2 ^ 46 := Nat.pow_le_pow_right (by norm_num) he
  calc _ ≤ 160000 * (2 * 2 ^ 46 * (2 * 2 ^ 46 + 1)) + 1 := by
        have := a k hk
        gcongr
    _ < 2 ^ W := by decide

/-- A stored reversed array. -/
def Rev (k m : ℕ) (v : ℕ → ℤ) (Y : ℕ) : Prop := ∃ v', Rep W (DD (nn k)) (2 ^ B) m v' Y ∧ ∀ j < DD (nn k), v' j = v (DD (nn k) - 1 - j)
theorem rvv_rev {k m : ℕ} (hk : k < 7) {v : ℕ → ℤ} {X : ℕ} (h : Rep W (DD (nn k)) (2 ^ B) m v X) (hm : m ≤ 2 ^ B) : Rev k m v (rvv k X) := rev_rep par (nn_pos hk) h hm

theorem dott_rep {k e m m' : ℕ} (hk : k < 7) (he : e ≤ 46) {u v : ℕ → ℤ} {X Y : ℕ} (hX : Rep W (DD (nn k)) (2 ^ B) m u X) (hY : Rev k m' v Y) (hm : m ≤ 2 ^ e) (hm' : m' ≤ 2 ^ e) :
    ∑ j ∈ range (DD (nn k)), u j * v j = dott k e X Y := by
  obtain ⟨v', hv, r⟩ := hY
  have hb : 2 ^ e ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (he.trans (by decide))
  exact dot_rep ⟨by decide, (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) he)).trans_lt (by decide)⟩ (DD_pos k hk) (re_rep (by decide) hX hm hb) (re_rep (by decide) hv hm' hb) hm hm' r (room hk he)

theorem seed_dots : dott 0 7 (XX 0) (rvv 0 (XX 0)) + dott 1 7 (XX 1) (rvv 1 (XX 1)) + dott 2 7 (XX 2) (rvv 2 (XX 2)) + dott 3 7 (XX 3) (rvv 3 (XX 3)) +
    dott 4 7 (XX 4) (rvv 4 (XX 4)) + dott 5 7 (XX 5) (rvv 5 (XX 5)) + dott 6 7 (XX 6) (rvv 6 (XX 6)) = 8072064 := by decide +kernel

theorem seed_self {k : ℕ} (hk : k < 7) : ∑ j ∈ range (DD (nn k)), seedV k j * seedV k j = dott k 7 (XX k) (rvv k (XX k)) :=
  dott_rep hk (by decide) (seed_rep hk) (rvv_rev hk (seed_rep hk) (by decide)) le_rfl le_rfl

theorem look_eq : ∀ k, k < 7 → look k = seedV k := by
  intro k hk
  have h := whole k hk
  unfold whole7 at h
  rw [Bool.and_eq_true] at h
  funext j
  unfold look seedV
  have e := Nat.eq_of_beq_eq_true h.1
  rw [← e]
  refine chd_eq (by decide) (Nat.mul_pos (nn_pos hk) (nn_pos hk)) (fun c hc => ?_) j
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h.2 c hc)

theorem crS_congr {f g : ℕ → ℕ → ℤ} (h : ∀ k < 7, f k = g k) (S : Sec) (hS : okS S = true) : crS f S = crS g S := by
  unfold crS; rw [h _ (of_decide_eq_true hS).1]

/-- **The literal seed is the stored array.** -/
theorem seed_EV : FCP.TreeRecords.vecG FCP.TreeRecords.ew' (fam sectors) = EV (fun _ => 1) seedV := by
  refine seed_arrays seedV ?_ ?_
  · rw [sum_congr rfl fun k hk => seed_self (mem_range.mp hk), ← seed_dots]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  · rw [← seed_cross']
    exact congrArg List.sum (List.map_congr_left fun S hS => crS_congr (fun k hk => (look_eq k hk).symm) S (sectors_shape S hS).1)

#print axioms seed_EV
end
end FCP.BlockArrays
