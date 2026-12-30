import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaAnchor

/-! The literal packed anchor contraction as eight signed swaps.

`packedAxisEight` is the sixteen-term contraction on axis eight and the colours 1, 2. Here its two
terms of each pair `j` are combined, for arbitrary packed coordinates `c` and every mask `m`:

  `(B c)(m) = Σ_{j<8} 2 g_j (m_a − m_b) · c(m xor 2^a xor 2^b)`,   `a = 3j+1`, `b = 3j+2`,

with `g_j = 1` for `j < 4` and `−1` otherwise (`packedAxisEight_swap`). A swap exchanges two unequal
bits, and a pair with equal bits contributes nothing. So the colour-zero bits and the pairs with
equal bits never change: these are the small invariant subspaces. -/

namespace FCP.AnchorSwap
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedMask
open FCP.BFSSMSYPackedCarrier FCP.BFSSMSYPackedBilinear
open scoped BigOperators
open private apply_coordinate from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaAnchor

/-- The two modes of pair `j`. -/
def sa (j : Fin 8) : Fin 24 := ⟨3 * j.val + 1, by omega⟩
def sb (j : Fin 8) : Fin 24 := ⟨3 * j.val + 2, by omega⟩
/-- The sign of `γ⁸` on pair `j`. -/
def gs (j : ℕ) : ℤ := if j < 4 then 1 else -1
/-- A bit as an integer. -/
def bt (m k : ℕ) : ℤ := if m.testBit k then 1 else 0
/-- The swap partner of a mask. -/
def swp (j : Fin 8) (m : Fin (2 ^ 24)) : Fin (2 ^ 24) := xorMask (xorMask m (sa j)) (sb j)

theorem swp_val (j : Fin 8) (m : Fin (2 ^ 24)) :
    (swp j m).val = (m.val ^^^ 2 ^ (3 * j.val + 1)) ^^^ 2 ^ (3 * j.val + 2) := rfl

/-- `−1` on an occupied mode. -/
def sg (m : Fin (2 ^ 24)) (i : Fin 24) : ℂ := if m.val.testBit i.val then -1 else 1

theorem sg_sq (m : Fin (2 ^ 24)) (i : Fin 24) : sg m i * sg m i = 1 := by
  unfold sg; split_ifs <;> norm_num

theorem sg_flip (m : Fin (2 ^ 24)) (i : Fin 24) : sg (xorMask m i) i = -sg m i := by
  unfold sg
  rw [xorMask_bit]
  cases m.val.testBit i.val <;> simp

theorem sg_other (m : Fin (2 ^ 24)) {i k : Fin 24} (h : i ≠ k) : sg (xorMask m i) k = sg m k := by
  unfold sg
  rw [xorMask_bit]
  have : decide (i.val = k.val) = false := decide_eq_false fun e => h (Fin.ext e)
  rw [this, Bool.xor_false]

theorem sign_succ (m : Fin (2 ^ 24)) (i : Fin 24) :
    packedSign m (i.val + 1) = packedSign m i.val * sg m i := by
  unfold packedSign sg
  rw [packedCount_succ]
  by_cases h : i ∈ decodeMask m
  · rw [ite_eq_left h, paritySign_succ, ite_eq_left ((mem_decodeMask m i).mp h)]; ring
  · rw [ite_eq_right h, Nat.add_zero, ite_eq_right (fun e => h ((mem_decodeMask m i).mpr e)), mul_one]

theorem sign_low (m : Fin (2 ^ 24)) (i : Fin 24) {k : ℕ} (hk : k ≤ i.val) :
    packedSign (xorMask m i) k = packedSign m k := by
  unfold packedSign
  rw [popcount_low, popcount_low]
  congr 2
  ext t
  simp only [Finset.mem_filter, mem_decodeMask, xorMask_bit]
  refine and_congr_left fun ht => ?_
  have : decide (i.val = t.val) = false := decide_eq_false (by omega)
  rw [this, Bool.xor_false]

theorem sign_sq (m : Fin (2 ^ 24)) (k : ℕ) : packedSign m k * packedSign m k = 1 := by
  unfold packedSign paritySign; split_ifs <;> norm_num

/-- The two sign products of a pair. -/
theorem even_sign (j : Fin 8) (m : Fin (2 ^ 24)) :
    packedSign (swp j m) (sb j).val * packedSign (xorMask m (sa j)) (sa j).val = -sg m (sa j) := by
  have e : (sb j).val = (sa j).val + 1 := rfl
  unfold swp
  rw [sign_low _ _ le_rfl, e, sign_succ, sign_low _ _ le_rfl, sg_flip]
  linear_combination -sg m (sa j) * sign_sq m (sa j).val

theorem odd_sign (j : Fin 8) (m : Fin (2 ^ 24)) :
    packedSign (swp j m) ((sb j).val + 1) * packedSign (xorMask m (sa j)) ((sa j).val + 1) =
      -sg m (sb j) := by
  have e : (sb j).val = (sa j).val + 1 := rfl
  have hne : sa j ≠ sb j := fun h => by have := congrArg Fin.val h; omega
  rw [sign_succ]
  unfold swp
  rw [sg_flip, sign_low _ _ le_rfl, sg_other _ hne, e, sign_succ, sign_low _ _ le_rfl, sg_flip]
  linear_combination (-sg m (sb j) * (sg m (sa j) * sg m (sa j))) * sign_sq m (sa j).val -
    sg m (sb j) * sg_sq m (sa j)

theorem slot (j : Fin 8) (ρ : Fin 2) :
    colorModeEquiv ((spinPairEquiv (spinPairEquiv.symm (j, ρ))).1, (1 : Fin 3)) = sa j ∧
    colorModeEquiv ((spinPairEquiv (spinPairEquiv.symm (j, ρ))).1, (2 : Fin 3)) = sb j := by
  have h := spinIndex_val j ρ
  have hr := ρ.isLt
  have hd : (spinPairEquiv.symm (j, ρ)).val / 2 = j.val := by omega
  constructor <;> refine Fin.ext ?_ <;> rw [packedMode_numeric, hd]
  · change 1 + 3 * j.val = 3 * j.val + 1; omega
  · change 2 + 3 * j.val = 3 * j.val + 2; omega

/-- One literal term at a mask. -/
theorem term (j : Fin 8) (ρ : Fin 2) (c : PackedCoordinates) (m : Fin (2 ^ 24)) :
    packedBilinear (spinPairEquiv.symm (j, ρ), (1 : Fin 3)) (spinPairEquiv.symm (j, ρ), (2 : Fin 3)) c m =
      (Complex.I ^ ρ.val * Complex.I ^ ρ.val) * (packedSign (swp j m) ((sb j).val + ρ.val) *
        packedSign (xorMask m (sa j)) ((sa j).val + ρ.val)) * c (swp j m) := by
  have hv := spinIndex_val j ρ
  have hr := ρ.isLt
  have hm : (spinPairEquiv.symm (j, ρ)).val % 2 = ρ.val := by omega
  have h₁ := apply_coordinate (spinPairEquiv.symm (j, ρ)) (1 : Fin 3)
    (packedAction (spinPairEquiv.symm (j, ρ)) (2 : Fin 3) c) m
  have h₂ := apply_coordinate (spinPairEquiv.symm (j, ρ)) (2 : Fin 3) c (xorMask m (sa j))
  dsimp only at h₁ h₂
  rw [(slot j ρ).1, hm] at h₁
  rw [(slot j ρ).2, hm] at h₂
  refine h₁.trans ?_
  rw [h₂]
  unfold swp
  ring

theorem axis_sign (j : Fin 8) (ρ : Fin 2) : axisEightSign (spinPairEquiv.symm (j, ρ)).val = gs j.val := by
  have hv := spinIndex_val j ρ
  have hr := ρ.isLt
  unfold axisEightSign gs
  by_cases h : j.val < 4
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **Eight-swap formula** for arbitrary packed coordinates. -/
theorem packedAxisEight_swap (c : PackedCoordinates) (m : Fin (2 ^ 24)) :
    packedAxisEight c m = ∑ j : Fin 8,
      ((2 * gs j.val * (bt m.val (3 * j.val + 1) - bt m.val (3 * j.val + 2)) : ℤ) : ℂ) * c (swp j m) := by
  let ev : PackedCoordinates →ₗ[ℂ] ℂ := (EuclideanSpace.proj m).toLinearMap
  change ev (packedAxisEight c) = _
  unfold packedAxisEight packedContraction
  rw [map_sum, ← spinPairEquiv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht (ρ : Fin 2) : ev ((axisEightSign (spinPairEquiv.symm (j, ρ)).val : ℂ) •
      packedBilinear (spinPairEquiv.symm (j, ρ), (1 : Fin 3)) (spinPairEquiv.symm (j, ρ), (2 : Fin 3)) c) =
      (gs j.val : ℂ) * ((Complex.I ^ ρ.val * Complex.I ^ ρ.val) *
        (packedSign (swp j m) ((sb j).val + ρ.val) *
          packedSign (xorMask m (sa j)) ((sa j).val + ρ.val)) * c (swp j m)) := by
    rw [map_smul, smul_eq_mul, axis_sign]
    exact congrArg _ (term j ρ c m)
  rw [Fin.sum_univ_two, ht, ht]
  change (gs j.val : ℂ) * ((Complex.I ^ 0 * Complex.I ^ 0) * (packedSign (swp j m) (sb j).val *
      packedSign (xorMask m (sa j)) (sa j).val) * c (swp j m)) +
    (gs j.val : ℂ) * ((Complex.I ^ 1 * Complex.I ^ 1) * (packedSign (swp j m) ((sb j).val + 1) *
      packedSign (xorMask m (sa j)) ((sa j).val + 1)) * c (swp j m)) = _
  rw [even_sign, odd_sign, pow_zero, pow_one, Complex.I_mul_I]
  have hb (i : Fin 24) : sg m i = 1 - 2 * (bt m.val i.val : ℂ) := by
    unfold sg bt; split_ifs <;> norm_num
  rw [hb, hb]
  change _ = ((2 * gs j.val * (bt m.val (sa j).val - bt m.val (sb j).val) : ℤ) : ℂ) * _
  push_cast
  ring

end

#print axioms packedAxisEight_swap

end FCP.AnchorSwap
