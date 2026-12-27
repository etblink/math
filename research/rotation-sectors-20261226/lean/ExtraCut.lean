import GaugeCut
import ColourPartition

/-! LOCAL CANDIDATE, not qualified. Obligation D5 of `PROOF_OBLIGATION_ODD`, the partition (suggested by an independent reviewer).

The cone functions of `ColourPartition` are not normalised by the sum of squares, which destroys their symmetry, but divided by the constant `√(m+2)`. One extra function makes the squares add up to one. Its energy will be dropped, its gradient not. -/
set_option autoImplicit false

namespace FCP.ExtraCut
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.ValleyForm FCP.ColourPartition FCP.AngularCutoff FCP.ColourNet FCP.GaugeCut FCP.FrameField OpenPartialHomeomorph
local notation "Smooth" χ => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ

/-! ### Weights. -/
section Weights
variable {m : ℕ} (β γ : ℝ)

theorem step_mem (s : ℝ) : 0 ≤ step β γ s ∧ step β γ s ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem prod_mem (t : Fin m → ℝ) (s : Finset (Fin m)) : 0 ≤ ∏ j ∈ s, (1 - step β γ (t j)) ∧ ∏ j ∈ s, (1 - step β γ (t j)) ≤ 1 :=
  ⟨Finset.prod_nonneg fun j _ => sub_nonneg.mpr (step_mem β γ _).2, Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (step_mem β γ _).2) fun j _ => by linarith [(step_mem β γ (t j)).1]⟩

theorem raw_mem (t : Fin m → ℝ) (i : Option (Fin m)) : 0 ≤ raw β γ t i ∧ raw β γ t i ≤ 1 := by
  cases i with
  | none => exact prod_mem β γ t Finset.univ
  | some j => exact step_mem β γ _

theorem cover (t : Fin m → ℝ) (s : Finset (Fin m)) : 1 ≤ ∏ j ∈ s, (1 - step β γ (t j)) + ∑ j ∈ s, step β γ (t j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    nlinarith [(step_mem β γ (t a)).1, (prod_mem β γ t s).2]

theorem total_ge (t : Fin m → ℝ) : 1 / ((m : ℝ) + 1) ≤ total β γ t := by
  have h1 : 1 ≤ ∑ i, raw β γ t i := by rw [Fintype.sum_option]; exact cover β γ t Finset.univ
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option (Fin m)))) (f := raw β γ t)
  rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin] at h2
  push_cast at h2
  have h3 : ∑ i, raw β γ t i ^ 2 = total β γ t := rfl
  rw [h3] at h2
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem total_le (t : Fin m → ℝ) : total β γ t ≤ (m : ℝ) + 1 := by
  have h : total β γ t ≤ ∑ _i : Option (Fin m), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
    have := raw_mem β γ t i; nlinarith
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin]; simp

/-- The scaled functions and the extra one. -/
def part (i : Option (Option (Fin m))) (t : Fin m → ℝ) : ℝ := match i with
  | none => √(1 - total β γ t / ((m : ℝ) + 2))
  | some i => raw β γ t i / √((m : ℝ) + 2)

theorem inside_pos (t : Fin m → ℝ) : 0 < 1 - total β γ t / ((m : ℝ) + 2) := by
  have h : total β γ t / ((m : ℝ) + 2) ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := div_le_div_of_nonneg_right (total_le β γ t) (by positivity)
  have h2 : ((m : ℝ) + 1) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  linarith

theorem scaled_sum (t : Fin m → ℝ) : ∑ i : Option (Fin m), part β γ (some i) t ^ 2 = total β γ t / ((m : ℝ) + 2) := by
  simp only [part, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ (m : ℝ) + 2 by positivity), ← Finset.sum_div]; rfl

theorem part_sum (t : Fin m → ℝ) : ∑ i, part β γ i t ^ 2 = 1 := by
  rw [Fintype.sum_option, scaled_sum]
  change √(1 - total β γ t / ((m : ℝ) + 2)) ^ 2 + _ = 1
  rw [Real.sq_sqrt (inside_pos β γ t).le]; ring

/-- **What is kept covers a fixed share.** -/
theorem kept_share (t : Fin m → ℝ) : 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ ∑ i : Option (Fin m), part β γ (some i) t ^ 2 := by
  rw [scaled_sum, ← div_div]
  exact div_le_div_of_nonneg_right (total_ge β γ t) (by positivity)

theorem part_contDiff (i : Option (Option (Fin m))) : Smooth (part (m := m) β γ i) := by
  cases i with
  | none => exact (contDiff_const.sub ((ContDiff.sum fun j _ => (raw_contDiff β γ j).pow 2).div_const _)).sqrt fun t => (inside_pos β γ t).ne'
  | some i => exact (raw_contDiff β γ i).div_const _
end Weights

/-! ### One cone function, for any colour vector. -/
section Cone
variable (β γ κ : ℝ) (n : Fin 3 → ℝ)

/-- It depends on `|x · n|` and `|x|` only. -/
def cone (x : Boson 2) : ℝ := step β γ (‖along n (univUnitBall x)‖ ^ 2) / κ

theorem cone_eq (x : Boson 2) : cone β γ κ n x = step β γ (‖along n x‖ ^ 2 / (1 + ‖x‖ ^ 2)) / κ := by unfold cone; rw [along_ball]

theorem cone_contDiff : Smooth (cone β γ κ n) :=
  (((step_contDiff β γ).comp (along_sq_contDiff n)).div_const κ).comp OpenPartialHomeomorph.contDiff_univUnitBall

theorem cone_angular : Angular (cone β γ κ n) := by
  have e : cone β γ κ n = fun x => (fun G => step β γ (ratio n G) / κ) (gram x) := funext fun x => by simp only [ratio_gram]; rfl
  rw [e]
  refine angular_gram (N := 2) (φ := fun G => step β γ (ratio n G) / κ) fun x => ?_
  have hs : Smooth fun s : ℝ => step β γ s / κ := (step_contDiff β γ).div_const κ
  exact ((hs.differentiable (by simp)) _).comp (gram x) (ratio_differentiableAt n x)
end Cone

/-- **The partition.** -/
theorem exists_cut {η : ℝ} (hη : 0 < η) : ∃ (m : ℕ) (n : Fin m → Fin 3 → ℝ) (β γ κ : ℝ) (χ : Option (Option (Fin m)) → Boson 2 → ℝ) (D ρ e w : ℝ),
    (∀ j, ∑ b, n j b ^ 2 = 1) ∧ (∀ i, Smooth (χ i)) ∧ (∀ x, ∑ i, χ i x ^ 2 = 1) ∧ 0 ≤ D ∧ (∀ i x, ‖cutoffGradient (χ i) x‖ ≤ D) ∧
    (∀ j, χ (some (some j)) = cone β γ κ (n j)) ∧ (∀ v : Fin 3 → ℝ, ∑ b, v b ^ 2 = 1 → ∀ x, cone β γ κ v x ≠ 0 → ‖x - valley 1 (along v x) v‖ ≤ η * ‖along v x‖) ∧
    0 < ρ ∧ 0 < e ∧ (∀ x, χ (some none) x ≠ 0 → ρ ≤ ‖x‖ → e * ‖x‖ ^ 4 ≤ V x) ∧ 0 < w ∧ ∀ x, w ≤ ∑ i : Option (Fin m), χ (some i) x ^ 2 := by
  set β : ℝ := 1 / (1 + η ^ 2) with hβ
  have hη2 : 0 < 1 + η ^ 2 := by positivity
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := by rw [hβ, div_lt_one hη2]; nlinarith
  set γ : ℝ := (1 + β) / 2 with hγ
  have hβγ : β < γ := by linarith
  set κ : ℝ := √((1 + γ) / 2) with hκ
  have hκ2 : κ ^ 2 = (1 + γ) / 2 := Real.sq_sqrt (by linarith)
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ1 : κ < 1 := by nlinarith
  obtain ⟨m, e, he, hnet⟩ := exists_net (δ := (1 - κ) / 2) (by linarith)
  let n : Fin m → Fin 3 → ℝ := fun j => (e j).ofLp
  have hun : ∀ j, ∑ b, n j b ^ 2 = 1 := fun j => by rw [← EuclideanSpace.real_norm_sq_eq, he, one_pow]
  let X : Option (Option (Fin m)) → Boson 2 → ℝ := fun i z => part β γ i fun j => ‖along (n j) z‖ ^ 2
  have hX : ∀ i, Smooth (X i) := fun i => (part_contDiff β γ i).comp (contDiff_pi.mpr fun j => along_sq_contDiff (n j))
  choose C hC0 hC using fun i => gradient_bounded (hX i)
  have hg : 0 < (1 - γ) / 2 := by linarith
  refine ⟨m, n, β, γ, √((m : ℝ) + 2), fun i x => X i (univUnitBall x), ∑ i, C i, √(2 / (1 - γ)), (1 - (κ + (1 - κ) / 2) ^ 2) / 2, 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)), hun,
    fun i => (hX i).comp OpenPartialHomeomorph.contDiff_univUnitBall, fun x => part_sum β γ _, Finset.sum_nonneg fun i _ => hC0 i,
    fun i x => (hC i x).trans (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i)), fun j => rfl, fun v hv x hx => ?_, ?_, ?_, fun x hx hρ => ?_, by positivity, fun x => kept_share β γ _⟩
  · refine cone_of_ge _ hv hη.le x ?_
    have h1 : β < ‖along v (univUnitBall x)‖ ^ 2 := by
      by_contra h
      refine hx ?_
      have : step β γ (‖along v (univUnitBall x)‖ ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      unfold cone; rw [this, zero_div]
    have hp : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    rw [along_ball, lt_div_iff₀ hp, hβ, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hη2] at h1
    linarith
  · exact Real.sqrt_pos.mpr (div_pos two_pos (by linarith))
  · have : κ + (1 - κ) / 2 < 1 := by linarith
    have h0 : 0 ≤ κ + (1 - κ) / 2 := by linarith
    nlinarith
  · refine V_ge_net e hκ0 (by linarith) hnet x fun j => ?_
    have h1 : ‖along (n j) (univUnitBall x)‖ ^ 2 < γ := by
      by_contra h
      refine hx ?_
      have h2 : step β γ (‖along (n j) (univUnitBall x)‖ ^ 2) = 1 := Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
      change (∏ j, (1 - step β γ (‖along (n j) (univUnitBall x)‖ ^ 2))) / √((m : ℝ) + 2) = 0
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h2, sub_self]), zero_div]
    have hp : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    rw [along_ball, div_lt_iff₀ hp] at h1
    have h2 : 2 / (1 - γ) ≤ ‖x‖ ^ 2 := by
      have := (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).mpr hρ
      rwa [Real.sq_sqrt (div_nonneg zero_le_two (by linarith))] at this
    rw [div_le_iff₀ (by linarith)] at h2
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hκ2]
    change ‖along (n j) x‖ ^ 2 ≤ _
    nlinarith

#print axioms kept_share
#print axioms cone_angular
#print axioms exists_cut
end
end FCP.ExtraCut
