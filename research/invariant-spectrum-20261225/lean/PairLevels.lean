import Levels

/-! LOCAL CANDIDATE, not qualified. Levels of a sum of 16 pairs of anticommuting operators, on any complex normed space. -/
set_option autoImplicit false

namespace FCP.PairLevels
noncomputable section
open Polynomial

section Pairs
variable {R : Type*} [Ring R]

theorem pair_square {a b : R} (h : a * b + b * a = 0) : (a * b) * (a * b) = -(a * a) * (b * b) := by
  have h' : b * a = -(a * b) := by rw [add_comm] at h; exact eq_neg_of_add_eq_zero_left h
  calc (a * b) * (a * b) = a * (b * a) * b := by noncomm_ring
    _ = _ := by rw [h']; noncomm_ring

theorem pair_commute {a b c d : R} (h1 : a * c + c * a = 0) (h2 : a * d + d * a = 0) (h3 : b * c + c * b = 0) (h4 : b * d + d * b = 0) : (a * b) * (c * d) = (c * d) * (a * b) := by
  have e1 : a * c = -(c * a) := eq_neg_of_add_eq_zero_left h1
  have e2 : a * d = -(d * a) := eq_neg_of_add_eq_zero_left h2
  have e3 : b * c = -(c * b) := eq_neg_of_add_eq_zero_left h3
  have e4 : b * d = -(d * b) := eq_neg_of_add_eq_zero_left h4
  calc (a * b) * (c * d) = a * (b * c) * d := by noncomm_ring
    _ = -((a * c) * (b * d)) := by rw [e3]; noncomm_ring
    _ = -(c * (a * d) * b) := by rw [e1, e4]; noncomm_ring
    _ = _ := by rw [e2]; noncomm_ring
end Pairs

/-- The spacing. -/
def μ : ℝ := 1 / Real.sqrt 2
theorem μ_pos : 0 < μ := by unfold μ; positivity
theorem μ_sq : μ * μ = 1 / 2 := by unfold μ; rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {θ : Fin 16 → Fin 3 → E →L[ℂ] E}
  (car : ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0)
include car

theorem theta_half (s : Fin 16) (a : Fin 3) : θ s a * θ s a = (1 / 2 : ℂ) • 1 := by
  have h := car s s a a
  rw [ite_eq_left rfl, ← two_smul ℂ] at h
  rw [← h, smul_smul]; norm_num

variable {w : Fin 16 → ℂ}

theorem square (hw : ∀ s, w s * w s = -2) (s : Fin 16) : (w s • (θ s 1 * θ s 2)) * (w s • (θ s 1 * θ s 2)) = (1 / 2 : ℂ) • 1 := by
  have h := pair_square ((car s s 1 2).trans (ite_eq_right (by simp)))
  rw [smul_mul_smul_comm, hw, h, theta_half car, theta_half car, neg_mul, smul_mul_smul_comm, one_mul, smul_neg, smul_smul, ← neg_smul]
  norm_num

theorem commute (s t : Fin 16) : Commute (w s • (θ s 1 * θ s 2)) (w t • (θ t 1 * θ t 2)) := by
  by_cases h : s = t
  · rw [h]
  · have hz : ∀ a b : Fin 3, θ s a * θ t b + θ t b * θ s a = 0 := fun a b => (car s t a b).trans (ite_eq_right (by simp [h]))
    have hp : Commute (θ s 1 * θ s 2) (θ t 1 * θ t 2) := pair_commute (hz 1 1) (hz 1 2) (hz 2 1) (hz 2 2)
    exact (hp.smul_left _).smul_right _

/-- **Levels.** -/
theorem levels (hw : ∀ s, w s * w s = -2) {Y : E →L[ℝ] E} (hY : ∀ v, Y v = ∑ s, w s • θ s 1 (θ s 2 v)) : aeval Y (Levels.ladder μ (-((16 : ℕ) * μ)) (16 + 1)) = 0 := by
  let h : ℕ → (E →L[ℝ] E) := fun i => if hi : i < 16 then (w ⟨i, hi⟩ • (θ ⟨i, hi⟩ 1 * θ ⟨i, hi⟩ 2)).restrictScalars ℝ else 0
  have h1 : Y = ∑ i ∈ Finset.range 16, h i := by
    ext1 v
    rw [hY, _root_.sum_apply, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h, i.isLt, dite_true]; rfl
  rw [h1]
  refine Levels.levels μ_pos.ne' 16 h (fun i j => ?_) (fun i hi => ?_)
  · simp only [h]
    split_ifs with h1 h2 h2
    · exact ContinuousLinearMap.ext fun v => congrArg (fun T : E →L[ℂ] E => T v) (commute car ⟨i, h1⟩ ⟨j, h2⟩).eq
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.zero_left _
  · simp only [h, hi, dite_true, μ_sq]
    ext1 v
    refine (congrArg (fun T : E →L[ℂ] E => T v) (square car hw ⟨i, hi⟩)).trans ?_
    rw [Algebra.algebraMap_eq_smul_one]
    change ((1 / 2 : ℂ)) • v = (1 / 2 : ℝ) • v
    rw [← Complex.coe_smul]; norm_num

omit car in
/-- The filtered vector lies on the lowest level. -/
theorem lowest {Y : E →L[ℝ] E} {n : ℕ} {e : ℝ} (he : e = -(n * μ)) (h : aeval Y (Levels.ladder μ (-(n * μ)) (n + 1)) = 0) (v : E) : aeval Y ((X - C e) * Levels.filter μ n) v = 0 := by
  rw [he, map_mul, map_sub, aeval_X, aeval_C, Levels.filter_lowest h]; rfl

#print axioms levels
#print axioms lowest
end
end FCP.PairLevels
