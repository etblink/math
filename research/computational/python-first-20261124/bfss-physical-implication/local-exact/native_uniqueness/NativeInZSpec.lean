import NativeCompute
import Mathlib.Tactic.IntervalCases

/-! LOCAL CANDIDATE (not staged, not qualified). The table-based zero-weight test is the four torus conditions.

`inZ_iff`: for `s < 2^24`, `inZ s = true ↔ F0 s = 0 ∧ F1 s = 0 ∧ F2 s = 0 ∧ F3 s = 0`.
The two lookup tables are checked entry by entry (`decide`, 4096 entries each); the lane arithmetic has no
carries because every lane value lies in `[4, 28]`. -/
set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeInZSpec
open FCP.NativeCompute

/-- Signs of the four torus weights on the eight octal digits (rows of `F0 … F3`). -/
def eps (k a : ℕ) : ℤ :=
  match k with
  | 0 => if a < 4 then -1 else 1
  | 1 => if a % 4 < 2 then 1 else -1
  | 2 => if a % 4 = 0 ∨ a % 4 = 3 then -1 else 1
  | _ => if a % 2 = 0 then -1 else 1

def dig (v a : ℕ) : ℤ := 3 - 2 * (pc3T ((v >>> (3 * a)) % 8) : ℤ)

/-- Partial weight of a 12-bit half (digits `a = 0..3` of `v`, signs of digits `4h + a`). -/
def part (k h v : ℕ) : ℤ := eps k (4 * h) * dig v 0 + eps k (4 * h + 1) * dig v 1 +
  eps k (4 * h + 2) * dig v 2 + eps k (4 * h + 3) * dig v 3

def lane (h v : ℕ) : ℕ := (16 + part 0 h v).toNat + 64 * (16 + part 1 h v).toNat +
  4096 * (16 + part 2 h v).toNat + 262144 * (16 + part 3 h v).toNat

theorem tabL_spec : ∀ v < 4096, tabL v = lane 0 v := by decide +kernel
theorem tabH_spec : ∀ v < 4096, tabH v = lane 1 v := by decide +kernel

theorem pc3T_le (d : ℕ) (hd : d < 8) : pc3T d ≤ 3 := by interval_cases d <;> decide

theorem dig_bounds (v a : ℕ) : -3 ≤ dig v a ∧ dig v a ≤ 3 := by
  have h := pc3T_le ((v >>> (3 * a)) % 8) (Nat.mod_lt _ (by norm_num))
  unfold dig; omega

theorem eps_cases (k a : ℕ) : eps k a = 1 ∨ eps k a = -1 := by
  unfold eps; split <;> split_ifs <;> simp

theorem part_bounds (k h v : ℕ) : -12 ≤ part k h v ∧ part k h v ≤ 12 := by
  unfold part
  have b0 := dig_bounds v 0; have b1 := dig_bounds v 1; have b2 := dig_bounds v 2; have b3 := dig_bounds v 3
  rcases eps_cases k (4 * h) with e0 | e0 <;> rcases eps_cases k (4 * h + 1) with e1 | e1 <;>
    rcases eps_cases k (4 * h + 2) with e2 | e2 <;> rcases eps_cases k (4 * h + 3) with e3 | e3 <;>
    rw [e0, e1, e2, e3] <;> omega

/-- Digits of the halves are digits of `s`. -/
theorem lo0 (s : ℕ) : s % 4096 % 8 = s % 8 := by omega
theorem lo1 (s : ℕ) : ((s % 4096) >>> 3) % 8 = (s >>> 3) % 8 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  show (s % 4096 / 8) % 8 = (s / 8) % 8
  omega
theorem lo2 (s : ℕ) : ((s % 4096) >>> 6) % 8 = (s >>> 6) % 8 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  show (s % 4096 / 64) % 8 = (s / 64) % 8
  omega
theorem lo3 (s : ℕ) : ((s % 4096) >>> 9) % 8 = (s >>> 9) % 8 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  show (s % 4096 / 512) % 8 = (s / 512) % 8
  omega
theorem hi1 (s : ℕ) : ((s >>> 12) >>> 3) % 8 = (s >>> 15) % 8 := by rw [← Nat.shiftRight_add]
theorem hi2 (s : ℕ) : ((s >>> 12) >>> 6) % 8 = (s >>> 18) % 8 := by rw [← Nat.shiftRight_add]
theorem hi3 (s : ℕ) : ((s >>> 12) >>> 9) % 8 = (s >>> 21) % 8 := by rw [← Nat.shiftRight_add]

theorem F_parts (s : ℕ) :
    F0 s = part 0 0 (s % 4096) + part 0 1 (s >>> 12) ∧ F1 s = part 1 0 (s % 4096) + part 1 1 (s >>> 12) ∧
    F2 s = part 2 0 (s % 4096) + part 2 1 (s >>> 12) ∧ F3 s = part 3 0 (s % 4096) + part 3 1 (s >>> 12) := by
  simp only [part, dig, F0, F1, F2, F3, tw, digitPc, eps]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  simp only [Nat.shiftRight_zero, lo0, lo1, lo2, lo3, hi1, hi2, hi3]
  norm_num
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem inZ_iff (s : ℕ) (hs : s < 2 ^ 24) :
    inZ s = true ↔ F0 s = 0 ∧ F1 s = 0 ∧ F2 s = 0 ∧ F3 s = 0 := by
  have hlo : s % 4096 < 4096 := Nat.mod_lt _ (by norm_num)
  have hhi : s >>> 12 < 4096 := by rw [Nat.shiftRight_eq_div_pow]; omega
  obtain ⟨f0, f1, f2, f3⟩ := F_parts s
  unfold inZ
  rw [tabL_spec _ hlo, tabH_spec _ hhi, f0, f1, f2, f3]
  simp only [beq_iff_eq, lane, FCP.NativeInZData.laneTarget]
  have := part_bounds 0 0 (s % 4096); have := part_bounds 1 0 (s % 4096)
  have := part_bounds 2 0 (s % 4096); have := part_bounds 3 0 (s % 4096)
  have := part_bounds 0 1 (s >>> 12); have := part_bounds 1 1 (s >>> 12)
  have := part_bounds 2 1 (s >>> 12); have := part_bounds 3 1 (s >>> 12)
  omega

#print axioms tabL_spec
#print axioms inZ_iff

end FCP.NativeInZSpec
