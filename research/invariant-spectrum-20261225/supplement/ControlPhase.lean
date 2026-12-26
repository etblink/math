import PhaseCalc
import ControlColour

/-! CONTROL 2 of R4. `G = μ V/r` with `μ = 1/√2`. With another coefficient `a` the zero-point energy `½ΔG` does not cancel the lowest fermion level `16 μ r`: at every rank-one point the difference is `16 (a - μ) r`, which grows with `r`. -/
set_option autoImplicit false
namespace FCP.ControlPhase
noncomputable section
open LineCalc PotentialCalc PairLevels PhaseCalc Finset
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

/-- `G` with the coefficient `a`. -/
def Ga (a : ℝ) (x : B) : ℝ := a * (V x / ‖x‖)
def Ga₁ (a : ℝ) (p : Fin 9 × Fin 3) (x : B) : ℝ := a / μ * G₁ p x
def Ga₂ (a : ℝ) (p : Fin 9 × Fin 3) (x : B) : ℝ := a / μ * G₂ p x

theorem Ga_eq (a : ℝ) (x : B) : Ga a x = a / μ * G x := by unfold Ga G; have := μ_pos.ne'; field_simp

/-- These are its derivatives along the coordinates. -/
theorem Ga_D2 (a : ℝ) : D2 (Ga a) (Ga₁ a) (Ga₂ a) := fun p => by
  have hc := D1.const (p := p) (ι := Fin 9 × Fin 3) (a / μ)
  have h := G_D2 p
  refine ⟨?_, ?_⟩
  · have h1 := hc.mul h.1
    rw [show (fun x : B => a / μ * G x) = Ga a from funext fun x => (Ga_eq a x).symm] at h1
    exact h1.congr fun x _ => by unfold Ga₁; ring
  · exact (hc.mul h.2).congr fun x _ => by unfold Ga₂; ring

/-- **What is left over at a rank-one point.** -/
theorem leftover (a : ℝ) {x : B} (hx : x ≠ 0) (hV : V x = 0) : (1 / 2) * ∑ p, Ga₂ a p x - 16 * μ * ‖x‖ = 16 * (a - μ) * ‖x‖ := by
  have hμ := μ_pos.ne'
  have hG : G x = 0 := by unfold G; rw [hV]; simp
  unfold Ga₂
  rw [← mul_sum, G_laplace hx, hG]; field_simp; ring

/-- **The mutated cancellation is refuted**: it holds at rank one only for `a = μ`. -/
theorem wrong_coefficient_is_false {a : ℝ} (ha : a ≠ μ) : ¬ ∀ x : B, x ≠ 0 → V x = 0 → (1 / 2) * ∑ p, Ga₂ a p x = 16 * μ * ‖x‖ := by
  intro h
  let u : Fin 9 → ℝ := fun i => if i = 0 then 1 else 0
  let q : Fin 3 → ℝ := fun b => if b = 0 then 1 else 0
  have hn : ‖FCP.FrameField.valley 1 u q‖ = 1 := FCP.RankOne.valley_norm u q (by simp [u]) (by simp [q])
  have hx : FCP.FrameField.valley 1 u q ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hV : V (FCP.FrameField.valley 1 u q) = 0 := by rw [← V_eq]; exact FCP.ControlColour.V_valley u q
  have h1 := leftover a hx hV
  rw [h _ hx hV, sub_self, hn, mul_one] at h1
  exact ha (by linarith)
/-- The candidate's identity with `λ μ r` in place of `16 μ r`, at a rank-one point and for the constant function 1: the two sides differ by `(16 - λ) μ r e^{-G}`. So the identity is **false** for every `λ ≠ 16`. -/
theorem wrong_level_in_identity_is_false {l : ℝ} (hl : l ≠ 16) : ¬ ∀ x : B, x ≠ 0 →
    -(1 / 2 : ℝ) • ∑ p, u₂ (fun _ => 1) (fun _ => 0) (fun _ => 0) p x + (V x - l * μ * ‖x‖ - 0) • u (fun _ => 1) x =
      Real.exp (-G x) • (-(1 / 2 : ℝ) • ((0 : ℂ) + (2 * 0 : ℝ) • 1) + (-(13 / ‖x‖) + 3 * G x / ‖x‖) • 0 + (ρ x - 16 * G x / ‖x‖ ^ 2) • 1) := by
  intro h
  let w : Fin 9 → ℝ := fun i => if i = 0 then 1 else 0
  let q : Fin 3 → ℝ := fun b => if b = 0 then 1 else 0
  have hn : ‖FCP.FrameField.valley 1 w q‖ = 1 := FCP.RankOne.valley_norm w q (by simp [w]) (by simp [q])
  have hx : FCP.FrameField.valley 1 w q ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have h1 := h _ hx
  have h2 := scalar_identity (c := fun _ => 1) (c' := fun _ => 0) (c'' := fun _ => 0) 0 hx
  have h3 := h1.trans h2.symm
  rw [add_right_inj, hn] at h3
  unfold u at h3
  have h4 := Real.exp_pos (-G (FCP.FrameField.valley 1 w q))
  simp only [Complex.real_smul, mul_one, sub_zero] at h3
  have h5 : (V (FCP.FrameField.valley 1 w q) - l * μ) * Real.exp (-G (FCP.FrameField.valley 1 w q)) = (V (FCP.FrameField.valley 1 w q) - 16 * μ) * Real.exp (-G (FCP.FrameField.valley 1 w q)) := by exact_mod_cast h3
  have h6 := mul_right_cancel₀ h4.ne' h5
  have h7 : (l - 16) * μ = 0 := by linarith
  rcases mul_eq_zero.mp h7 with h8 | h8
  · exact hl (by linarith)
  · exact μ_pos.ne' h8

#print axioms leftover
#print axioms wrong_coefficient_is_false
#print axioms wrong_level_in_identity_is_false
end
end FCP.ControlPhase
