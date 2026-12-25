import Transport
import PairLevels

/-! LOCAL CANDIDATE, not qualified. Obligation S2 for the original field: at `anchorRay` the field is a sum of 16 commuting terms with square `1/2`, so its levels are `(-16 + 2 j)/√2`.

With `Transport.same_anchor`: at every rank-one point the filtered vector lies on the lowest level, and its norm is the same positive number `z₀`. -/
set_option autoImplicit false

namespace FCP.AnchorLevels
noncomputable section
open OAI OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A Polynomial
open private gamma_eight normalizedComposition from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaAnchor

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

theorem car (s t : Fin 16) (a b : Fin 3) : (M).theta s a * (M).theta t b + (M).theta t b * (M).theta s a = if (s, a) = (t, b) then 1 else 0 := by
  refine ((M).theta_CAR s t a b).trans ?_
  by_cases h : s = t ∧ a = b
  · rw [ite_eq_left h, ite_eq_left (Prod.ext h.1 h.2)]; exact one_smul ℕ _
  · rw [ite_eq_right h, ite_eq_right fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩]; exact zero_smul ℕ (1 : Fermion 2 →L[ℂ] Fermion 2)

/-- The coefficient of the pair `s`. -/
def w (s : Fin 16) : ℂ := Complex.I * (Real.sqrt 2 : ℂ) * (axisEightSign s.val : ℂ)

theorem w_sq (s : Fin 16) : w s * w s = -2 := by
  have h : (axisEightSign s.val : ℂ) * (axisEightSign s.val : ℂ) = 1 := by unfold axisEightSign; split_ifs <;> norm_num
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold w
  linear_combination (Complex.I * Complex.I * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) * h + (Complex.I * Complex.I) * h2 + 2 * Complex.I_mul_I

theorem half_two : (((1 / Real.sqrt 2 : ℝ)) : ℂ) * 2 = (Real.sqrt 2 : ℂ) := by
  have h : (1 / Real.sqrt 2 : ℝ) * 2 = Real.sqrt 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity), Real.mul_self_sqrt (by norm_num)]
  exact_mod_cast h

/-- The field at the anchor is the sum of the pairs. -/
theorem field_sum (v : Fermion 2) : FieldPowers.Y anchorRay v = ∑ s : Fin 16, w s • (M).theta s (1 : Fin 3) ((M).theta s (2 : Fin 3) v) := by
  rw [Channel.field_anchor]
  unfold originalTrialK
  have c1 : (0 : TrialColor) + 1 = (1 : Fin 3) := by decide
  have c2 : (0 : TrialColor) + 2 = (2 : Fin 3) := by decide
  simp only [c1, c2, _root_.sum_apply, _root_.smul_apply, gamma_eight, normalizedComposition]
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s (fun t _ h => by rw [ite_eq_right (Ne.symm h), zero_smul]) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  unfold w
  linear_combination (Complex.I * (axisEightSign s.val : ℂ)) * half_two

open PairLevels (μ μ_pos)
theorem e₀_eq : Channel.e₀ = -((16 : ℕ) * μ) := by unfold Channel.e₀ μ; push_cast; ring

/-- **Levels of the original field at the anchor.** -/
theorem anchor_levels : aeval (FieldPowers.Y anchorRay) (Levels.ladder μ (-((16 : ℕ) * μ)) (16 + 1)) = 0 :=
  PairLevels.levels car w_sq field_sum

/-- The filter on the lowest level. -/
def P : ℝ[X] := Levels.filter μ 16

/-- The filtered vector. -/
def Zp (x : Boson 2) : Fermion 2 := FieldPowers.Z P x

/-- The norm of the filtered vector at rank one. -/
def z₀ : ℝ := ‖Zp anchorRay‖

theorem z₀_pos : 0 < z₀ := norm_pos_iff.mpr (Channel.channel P (by unfold P; rw [e₀_eq, Levels.filter_eval μ_pos.ne']; exact one_ne_zero))

theorem anchor_lowest : FieldPowers.Z ((X - C Channel.e₀) * P) anchorRay = 0 := PairLevels.lowest e₀_eq anchor_levels _

/-- **Every rank-one point**: same norm, lowest level. -/
theorem rank_one_point (n : Fin 9 → ℝ) (q : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1) (hq : ∑ b, q b ^ 2 = 1) :
    ‖Zp (FrameField.valley 1 n q)‖ = z₀ ∧ FieldPowers.Z ((X - C Channel.e₀) * P) (FrameField.valley 1 n q) = 0 :=
  ⟨Transport.same_anchor n q hn hq P, norm_eq_zero.mp ((Transport.same_anchor n q hn hq _).trans (norm_eq_zero.mpr anchor_lowest))⟩

#print axioms anchor_levels
#print axioms z₀_pos
#print axioms rank_one_point
end
end FCP.AnchorLevels
