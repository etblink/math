import PotCore

/-! LOCAL CANDIDATE, not qualified. `X(γ⁸γ⁷γ⁰ ⊗ 1)` is diagonal in the packed basis.

The matrix pairs the two real spinors of each mode, so the operator is `Σ (1 - 2 n)` over the 24 modes (`occ_ew`). A state of the array of block
occupation `k` has `4k` occupied modes; the value is `24 - 8k` (`occ_av`). -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.PotOp
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.LiteralGenerators FCP.ColourSpin
open FCP.PackedColumns FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedCarrier FCP.BFSSMSYPackedBilinear
open FCP.TriangleGauge (sp b3 bz tri ps Cfg ew om mk mk_bits)
open FCP.TreeRecords (ew')
open FCP.BlockColumns (bl blk)
open FCP.BlockArrays (bs cf stt nn dgt exV DD cf_block)

/-- The partner spinor. -/
def pb (b : Fin 16) : Fin 16 := ⟨b.val / 2 * 2 + (1 - b.val % 2), by omega⟩
theorem pb_mode : ∀ (b : Fin 16) (a : Fin 3), md (pb b) a = md b a := by decide
theorem pb_par : ∀ b : Fin 16, (pb b).val % 2 = 1 - b.val % 2 := by decide
theorem q_pair : ∀ b b', q3 0 1 2 b b' = if b' = pb b then (if b.val % 2 = 0 then -1 else 1) else 0 := by decide +kernel

theorem low_succ (β : Fin 24 → ZMod 2) (m : Fin 24) : low β (m.val + 1) = low β m.val + β m := by
  unfold low
  have e (k : Fin 24) : (if k.val < m.val + 1 then β k else 0) = (if k.val < m.val then β k else 0) + if k = m then β k else 0 := by
    by_cases h : k = m
    · subst h; simp
    · have : k.val ≠ m.val := fun h' => h (Fin.ext h')
      by_cases h' : k.val < m.val
      · simp [h, h', show k.val < m.val + 1 by omega]
      · simp [h, h', show ¬ k.val < m.val + 1 by omega]
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
theorem low_flp (β : Fin 24 → ZMod 2) (m : Fin 24) : low (flp β m) m.val = low β m.val := by
  unfold low flp; refine sum_congr rfl fun k _ => ?_
  by_cases h' : k.val < m.val
  · have : k ≠ m := fun e => by rw [e] at h'; omega
    simp [h', this]
  · simp [h']
def sgn2 (u : ZMod 2) : ℤ := if u = 0 then 1 else -1
/-- The phase of a pair. -/
theorem phase (b : Fin 16) (a : Fin 3) (β : Fin 24 → ZMod 2) :
    ((if b.val % 2 = 0 then -1 else 1 : ℤ) : ℂ) * (ip (ex1 (pb b) a β) * ip (ex1 b a (flp β (md b a)))) = -(Complex.I * (sgn2 (β (md b a)) : ℂ)) := by
  unfold ex1; rw [pb_mode, pb_par]
  have f1 : (flp β (md b a)) (md b a) = β (md b a) + 1 := by unfold flp; rw [ite_eq_left rfl]
  have h : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
  rcases h with h | h
  · rw [h, ite_eq_left rfl]
    simp only [Nat.sub_zero, Nat.add_zero, low_succ, low_flp]
    generalize low β (md b a).val = u; generalize β (md b a) = v
    have k : ∀ u v : ZMod 2, ((1 : ℕ) : ZMod 4) + dbl (u + v) + (((0 : ℕ) : ZMod 4) + dbl u) = 1 + dbl v := by decide
    rw [← ip_add, k, ip_add, ip_one]
    have : ip (dbl v) = (sgn2 v : ℂ) := by
      have : v = 0 ∨ v = 1 := by revert v; decide
      rcases this with rfl | rfl
      · rw [show dbl 0 = 0 by decide, ip_zero]; simp [sgn2]
      · rw [show dbl 1 = 2 by decide, ip_two]; simp [sgn2]
    rw [this]; push_cast; ring
  · rw [h, ite_eq_right (by decide)]
    simp only [Nat.sub_self, Nat.add_zero, low_succ, low_flp, f1]
    generalize low β (md b a).val = u; generalize β (md b a) = v
    have k : ∀ u v : ZMod 2, ((0 : ℕ) : ZMod 4) + dbl u + (((1 : ℕ) : ZMod 4) + dbl (u + (v + 1))) = 1 + (2 + dbl v) := by decide
    rw [← ip_add, k, ip_add, ip_one, ip_add, ip_two]
    have : ip (dbl v) = (sgn2 v : ℂ) := by
      have : v = 0 ∨ v = 1 := by revert v; decide
      rcases this with rfl | rfl
      · rw [show dbl 0 = 0 by decide, ip_zero]; simp [sgn2]
      · rw [show dbl 1 = 2 by decide, ip_two]; simp [sgn2]
    rw [this]; push_cast; ring

theorem pair_em (b : Fin 16) (a : Fin 3) (m : Fin (2 ^ 24)) :
    packedBilinear (b, a) (pb b, a) (em m) = (ip (ex1 (pb b) a (bits m)) * ip (ex1 b a (flp (bits m) (md b a)))) • em m := by
  unfold packedBilinear; dsimp only
  rw [action_column, action_smul, action_column, bits_xor, pb_mode, xor_xor, smul_smul]

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
theorem G3_sum (T : Idx → V →L[ℂ] V) (w : V) : Dv T G3 w = ∑ b, ∑ a, ((if b.val % 2 = 0 then -1 else 1 : ℤ) : ℂ) • T (b, a) (T (pb b, a) w) := by
  unfold Dv; rw [Fintype.sum_prod_type]; refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (pb b, a)]
  · have : G3 (b, a) (pb b, a) = ((if b.val % 2 = 0 then -1 else 1 : ℤ) : ℂ) := by
      unfold G3; dsimp only; rw [ite_eq_left rfl, q_pair, ite_eq_left rfl]
    rw [this]
  · rintro ⟨b', a'⟩ _ h
    have : G3 (b, a) (b', a') = 0 := by
      unfold G3; dsimp only
      by_cases ha : a = a'
      · subst ha; rw [ite_eq_left rfl, q_pair, ite_eq_right fun e => h (by rw [e])]; simp
      · rw [ite_eq_right ha]
    rw [this, zero_smul]
  · exact fun h => absurd (mem_univ _) h
theorem half_two (q e : ℂ) (s : ℤ) {u v : V} (h : (2 : ℂ) • u = e • v) (h' : q * e = -(Complex.I * s)) : Complex.I • q • u = ((s : ℂ) / 2) • v := by
  have : u = (1 / 2 : ℂ) • ((2 : ℂ) • u) := by rw [smul_smul]; norm_num
  rw [this, h, smul_smul, smul_smul, smul_smul]; congr 1
  linear_combination (Complex.I / 2) * h' - (s / 2 : ℂ) * Complex.I_mul_I
end Generic

theorem pair_ew (b : Fin 16) (a : Fin 3) (z : Cfg) : Complex.I • (((if b.val % 2 = 0 then -1 else 1 : ℤ) : ℂ) • th (b, a) (th (pb b, a) (ew' z))) = ((sgn2 (bz z (md b a)) : ℂ) / 2) • ew' z := by
  refine half_two _ (ip (ex1 (pb b) a (bz z)) * ip (ex1 b a (flp (bz z) (md b a)))) (sgn2 (bz z (md b a))) ?_ (phase b a (bz z))
  have h := packedBilinear_intertwines (b, a) (pb b, a) (em (mk z))
  rw [pair_em, mk_bits, map_smul] at h
  have s : ew' z = ip (om z) • packedCarrier (em (mk z)) := map_smul packedCarrier _ _
  rw [s, map_smul, map_smul, smul_comm (2 : ℂ), smul_comm _ (ip (om z))]
  exact congrArg _ h.symm

theorem sum_tri (f : Fin 8 → Fin 3 → ℤ) : ∑ b : Fin 16, ∑ a : Fin 3, f (tri (md b a)) (ps (md b a)) = 2 * ∑ j, ∑ x, f j x := by
  have e : ∑ b : Fin 16, ∑ a : Fin 3, f (tri (md b a)) (ps (md b a)) = 2 * ∑ m : Fin 24, f (tri m) (ps m) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [md]
    ring
  rw [e]; congr 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [tri, ps]
  ring

def g2' (t : Fin 8) : ℤ := ∑ x, sgn2 (b3 t x)
theorem g_stt : ∀ k < 7, ∀ d < nn k, g2' (stt k d).1 + g2' (stt k d).2 = 6 - 2 * (k : ℤ) := by decide +kernel
theorem occ_count {k j : ℕ} (hk : k < 7) (hj : j < DD (nn k)) : ∑ b : Fin 16, ∑ a : Fin 3, sgn2 (bz (cf k j) (md b a)) = 2 * (24 - 8 * (k : ℤ)) := by
  have h := sum_tri fun t x => sgn2 (b3 (cf k j t) x)
  refine h.trans ?_
  have e : ∑ t, ∑ x, sgn2 (b3 (cf k j t) x) = ∑ b : Fin 4, (g2' (cf k j (bl b 0)) + g2' (cf k j (bl b 1))) := by
    change ∑ t, g2' (cf k j t) = _
    rw [Fin.sum_univ_eight, Fin.sum_univ_four]
    simp only [add_assoc]; rfl
  have s (b : Fin 4) : g2' (cf k j (bl b 0)) + g2' (cf k j (bl b 1)) = 6 - 2 * (k : ℤ) := by
    have c := cf_block k j b
    rw [← g_stt k hk (dgt (nn k) b j) (FCP.BlockArrays.dgt_lt (FCP.BlockArrays.nn_pos hk) b j), ← c]
  rw [e]; simp only [s]; simp; ring
theorem occ_bs {k j : ℕ} (hk : k < 7) (hj : j < DD (nn k)) : Complex.I • Dv th G3 (bs k j) = ((24 - 8 * (k : ℤ) : ℤ) : ℂ) • bs k j := by
  rw [G3_sum, smul_sum]; simp only [smul_sum]
  have h (b : Fin 16) (a : Fin 3) := pair_ew b a (cf k j)
  have e : bs k j = ew' (cf k j) := rfl
  rw [e]; simp only [h, ← sum_smul]; congr 1
  have c := congrArg (Int.cast : ℤ → ℂ) (occ_count hk hj)
  push_cast at c ⊢
  simp only [← sum_div]; rw [c]; ring

#print axioms occ_bs
end
end FCP.PotOp
