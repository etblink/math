import RankOne
import PotentialCalc

/-! CONTROL 3 of R4. `RankOne.rank_one` lets the colour direction depend on `x`. With one fixed colour direction the statement is **false**, whatever the constant. -/
set_option autoImplicit false
namespace FCP.ControlColour
noncomputable section
open OAI.BFSSQuantum FCP.FrameField FCP.ValleyForm FCP.RankOne

/-- The potential vanishes at rank one. -/
theorem V_valley (u : Fin 9 → ℝ) (q : Fin 3 → ℝ) : V (valley 1 u q) = 0 := by
  rw [PotentialCalc.V_eq]
  have e : ∀ a b, PotentialCalc.M a b (valley 1 u q) = (∑ i, u i ^ 2) * (q a * q b) := fun a b => by
    unfold PotentialCalc.M
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (1 * u i * q a) * (1 * u i * q b) = _; ring
  unfold PotentialCalc.V
  simp only [e]; ring

theorem exists_orthogonal (q : Fin 3 → ℝ) : ∃ q' : Fin 3 → ℝ, ∑ b, q' b ^ 2 = 1 ∧ ∑ b, q' b * q b = 0 := by
  by_cases h0 : q 0 = 0 ∧ q 1 = 0
  · exact ⟨![1, 0, 0], by simp [Fin.sum_univ_three], by simp [Fin.sum_univ_three, h0.1]⟩
  · have hp : 0 < q 0 ^ 2 + q 1 ^ 2 := by rcases not_and_or.mp h0 with h | h <;> positivity
    have hs := Real.sq_sqrt hp.le
    refine ⟨![q 1 / Real.sqrt (q 0 ^ 2 + q 1 ^ 2), -q 0 / Real.sqrt (q 0 ^ 2 + q 1 ^ 2), 0], ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      change (q 1 / _) ^ 2 + (-q 0 / _) ^ 2 + (0 : ℝ) ^ 2 = 1
      rw [div_pow, div_pow, hs]; field_simp; ring
    · rw [Fin.sum_univ_three]
      change q 1 / _ * q 0 + -q 0 / _ * q 1 + 0 * q 2 = 0
      ring

/-- **The mutated statement is refuted.** -/
theorem fixed_colour_is_false (C : ℝ) (q : Fin 3 → ℝ) :
    ¬ ∀ x : Boson 2, x ≠ 0 → ∃ n : Fin 9 → ℝ, ∑ i, n i ^ 2 = 1 ∧ ‖‖x‖⁻¹ • x - valley 1 n q‖ ^ 2 ≤ C * V x / ‖x‖ ^ 4 := by
  intro h
  obtain ⟨q', h1, h2⟩ := exists_orthogonal q
  let u : Fin 9 → ℝ := fun i => if i = 0 then 1 else 0
  have hu : ∑ i, u i ^ 2 = 1 := by simp [u]
  have hn : ‖valley 1 u q'‖ = 1 := valley_norm u q' hu h1
  obtain ⟨n, -, hle⟩ := h (valley 1 u q') (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero))
  rw [V_valley, mul_zero, zero_div, hn, inv_one, one_smul] at hle
  have h0 : valley 1 u q' = valley 1 n q := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hle (sq_nonneg _))))
  have h3 : ∀ b, q' b = n 0 * q b := fun b => by
    have := congrArg (fun x : Boson 2 => x (0, b)) h0
    change 1 * u 0 * q' b = 1 * n 0 * q b at this
    simpa [u] using this
  have h4 : ∑ b, q' b ^ 2 = n 0 * ∑ b, q' b * q b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [sq]; nth_rw 2 [h3 b]; ring
  rw [h1, h2, mul_zero] at h4
  exact one_ne_zero h4
#print axioms fixed_colour_is_false
end
end FCP.ControlColour
