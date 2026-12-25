import PhaseCalc
import ShellMass

/-! LOCAL CANDIDATE, not qualified. Obligation S9 for `G = V/(√2 r)`: the masses `∫ e^{-2G}` over the shells `2^j ≤ ‖x‖ < 2^{j+1}`. -/
set_option autoImplicit false

namespace FCP.Exponent
noncomputable section
open LineCalc PotentialCalc PhaseCalc PairLevels ShellMass Finset MeasureTheory
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

theorem V_continuous : Continuous (V : B → ℝ) := by unfold V M; fun_prop

theorem G_continuousOn : ContinuousOn (G : B → ℝ) {0}ᶜ := by
  unfold G
  exact continuousOn_const.mul (V_continuous.continuousOn.div continuous_norm.continuousOn fun x hx => norm_ne_zero_iff.mpr hx)

theorem V_double (x : B) : V ((2 : ℝ) • x) = 16 * V x := by
  have h : ∀ a b, M a b ((2 : ℝ) • x) = 4 * M a b x := fun a b => by
    unfold M; rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  unfold V; simp only [h]; ring

theorem G_double (x : B) : G ((2 : ℝ) • x) = 8 * G x := by
  unfold G
  rw [V_double, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  by_cases hx : ‖x‖ = 0
  · rw [hx]; simp
  · field_simp; ring

/-- `V ≤ ‖x‖² d²`, `d` the distance to the ray `t e₈ ⊗ e₀`. -/
theorem V_near (x : B) (t : ℝ) : V x ≤ ‖x‖ ^ 2 * ‖x - t • e (8, 0)‖ ^ 2 := by
  have h1 : M 1 1 x + M 2 2 x ≤ ‖x - t • e (8, 0)‖ ^ 2 := by
    rw [← T_eq]
    have e1 : ∀ c : Fin 3, c ≠ 0 → M c c (x - t • e (8, 0)) = M c c x := fun c hc => by
      unfold M; refine sum_congr rfl fun i _ => ?_
      have : (x - t • e ((8 : Fin 9), (0 : Fin 3))) (i, c) = x (i, c) := by
        rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply]; simp [hc]
      rw [this]
    have h0 : 0 ≤ M 0 0 (x - t • e (8, 0)) := sum_nonneg fun i _ => mul_self_nonneg _
    unfold T; rw [e1 1 (by decide), e1 2 (by decide)]; linarith
  have hM : ∀ c, 0 ≤ M c c x := fun c => sum_nonneg fun i _ => mul_self_nonneg _
  rw [← T_eq x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by unfold T; linarith [hM 0, hM 1, hM 2]))
  unfold V T
  nlinarith [hM 0, hM 1, hM 2, sq_nonneg (M 0 1 x), sq_nonneg (M 0 2 x), sq_nonneg (M 1 2 x), mul_nonneg (hM 1) (hM 2), mul_nonneg (hM 0) (hM 1), mul_nonneg (hM 0) (hM 2), mul_nonneg (hM 1) (hM 1), mul_nonneg (hM 2) (hM 2)]

/-- Centres of the balls for the lower bound. -/
def centre (j : ℕ) : B := (3 * 2 ^ j : ℝ) • e (8, 0)

theorem ball_shell (j : ℕ) {x : B} (hx : x ∈ Metric.ball (centre j) ((1 / 2 : ℝ) ^ j)) : 2 ^ (j + 1) ≤ ‖x‖ ∧ ‖x‖ < 2 ^ (j + 2) := by
  have h1 : ‖centre j‖ = 3 * 2 ^ j := by unfold centre; rw [norm_smul, PiLp.norm_single]; simp
  rw [mem_ball_iff_norm] at hx
  have h2 : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h4 := norm_sub_norm_le (centre j) x
  have h5 := norm_sub_norm_le x (centre j)
  rw [norm_sub_rev] at h4
  rw [pow_succ, pow_add]; constructor <;> nlinarith

theorem G_ball (j : ℕ) (x : B) (hx : x ∈ Metric.ball (centre j) ((1 / 2 : ℝ) ^ j)) : G x ≤ 4 := by
  obtain ⟨a1, a2⟩ := ball_shell j hx
  have hr : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) a1
  have h1 := V_near x (3 * 2 ^ j)
  rw [mem_ball_iff_norm] at hx
  have h2 : ‖x - centre j‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
  have h3 : V x / ‖x‖ ≤ ‖x‖ * ((1 / 2 : ℝ) ^ j) ^ 2 := by
    rw [div_le_iff₀ hr]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (le_of_eq (by ring)))
  have h4 : ‖x‖ * ((1 / 2 : ℝ) ^ j) ^ 2 ≤ 4 := by
    have h5 : ((1 / 2 : ℝ) ^ j) * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
    have h6 : ((1 : ℝ) / 2) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h7 : (0 : ℝ) < (1 / 2) ^ j := by positivity
    calc ‖x‖ * ((1 / 2 : ℝ) ^ j) ^ 2 ≤ 2 ^ (j + 2) * ((1 / 2 : ℝ) ^ j) ^ 2 := mul_le_mul_of_nonneg_right a2.le (by positivity)
      _ = 4 * (((1 / 2 : ℝ) ^ j) * 2 ^ j) * (1 / 2) ^ j := by rw [pow_add]; ring
      _ ≤ 4 := by rw [h5]; linarith
  have h8 : μ ≤ 1 := by nlinarith [μ_sq, μ_pos]
  unfold G
  calc μ * (V x / ‖x‖) ≤ 1 * (V x / ‖x‖) := mul_le_mul_of_nonneg_right h8 (div_nonneg (V_nonneg' x) hr.le)
    _ ≤ 4 := by linarith

/-! ### Good shells. -/

/-- The factor of a moment. -/
def N₀ : ℝ := 16 * 2 ^ 27
/-- The factor of a good shell. -/
def R₀ : ℝ := 4 / ((1 / 2 : ℝ) ^ 27) ^ 2

theorem rank_B : Module.finrank ℝ B = 27 := by rw [finrank_euclideanSpace]; simp

theorem G_shell (j : ℕ) : ∫ x in shell (j + 1), (1 + G x) ^ 4 * Real.exp (-(2 * G x)) ≤ N₀ * mass G j := by
  have h := moment_le G_continuousOn G_nonneg G_double j
  rw [rank_B] at h; exact h

theorem mass_pos (j : ℕ) : 0 < mass (G : B → ℝ) (j + 1) := by
  refine lt_of_lt_of_le ?_ (mass_lower G_continuousOn centre (fun j _ hx => ball_shell j hx) G_ball j)
  have : 0 < (volume : Measure B).real (Metric.ball (0 : B) 1) := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  positivity

/-- **Good shells exist arbitrarily far out.** -/
theorem good_shell (J : ℕ) : ∃ j ≥ J, mass (G : B → ℝ) (j + 1) + mass (G : B → ℝ) (j + 2) ≤ R₀ * mass (G : B → ℝ) (j + 3) := by
  have hv : 0 < (volume : Measure B).real (Metric.ball (0 : B) 1) := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  refine good_index (a := fun j => mass (G : B → ℝ) (j + 1)) (c := Real.exp (-(2 * 4)) * (volume : Measure B).real (Metric.ball (0 : B) 1)) (ρ := (1 / 2 : ℝ) ^ 27) (by positivity) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (fun j => ?_) J
  have h := mass_lower G_continuousOn centre (fun j _ hx => ball_shell j hx) G_ball j
  rw [rank_B] at h; exact h

/-! ### Comparison of norms. -/
variable {W : Type*} [NormedAddCommGroup W]

theorem weight_on (j : ℕ) : IntegrableOn (fun x : B => (1 + G x) ^ 4 * Real.exp (-(2 * G x))) (shell j) :=
  integrable_shell (((continuousOn_const.add G_continuousOn).pow 4).mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul G_continuousOn).neg)) j

theorem shell_disjoint {i j : ℕ} (h : i < j) : Disjoint (shell (E := B) i) (shell j) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
  linarith [h1.2, h2.1]

theorem upper {Ψ : B → W} {D : ℝ} (hD : 0 ≤ D) {j : ℕ} (hg : mass (G : B → ℝ) (j + 1) + mass (G : B → ℝ) (j + 2) ≤ R₀ * mass (G : B → ℝ) (j + 3))
    (hi : Integrable fun x => ‖Ψ x‖ ^ 2) (hs : ∀ x, Ψ x ≠ 0 → 2 ^ (j + 2) ≤ ‖x‖ ∧ ‖x‖ < 2 ^ (j + 5))
    (hp : ∀ x, 2 ^ (j + 2) ≤ ‖x‖ → ‖Ψ x‖ ^ 2 ≤ D * ((1 + G x) ^ 4 * Real.exp (-(2 * G x)))) : ∫ x, ‖Ψ x‖ ^ 2 ≤ D * N₀ * (R₀ + 1) * mass (G : B → ℝ) (j + 3) := by
  let S : Set B := (shell (j + 2) ∪ shell (j + 3)) ∪ shell (j + 4)
  have hd1 : Disjoint (shell (E := B) (j + 2)) (shell (j + 3)) := shell_disjoint (by omega)
  have hd2 : Disjoint (shell (E := B) (j + 2) ∪ shell (j + 3)) (shell (j + 4)) := Disjoint.union_left (shell_disjoint (by omega)) (shell_disjoint (by omega))
  have hS : ∀ x, x ∉ S → ‖Ψ x‖ ^ 2 = 0 := fun x hx => by
    by_contra h
    have h0 : Ψ x ≠ 0 := fun h' => h (by rw [h']; simp)
    obtain ⟨a, b⟩ := hs x h0
    apply hx
    by_cases h3 : ‖x‖ < 2 ^ (j + 3)
    · exact Or.inl (Or.inl ⟨a, h3⟩)
    · by_cases h4 : ‖x‖ < 2 ^ (j + 4)
      · exact Or.inl (Or.inr ⟨not_lt.mp h3, h4⟩)
      · exact Or.inr ⟨not_lt.mp h4, b⟩
  have hmS : MeasurableSet S := ((shell_measurable _).union (shell_measurable _)).union (shell_measurable _)
  have hw : IntegrableOn (fun x : B => (1 + G x) ^ 4 * Real.exp (-(2 * G x))) S := ((weight_on _).union (weight_on _)).union (weight_on _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun x hx => hS x hx]
  calc ∫ x in S, ‖Ψ x‖ ^ 2 ≤ ∫ x in S, D * ((1 + G x) ^ 4 * Real.exp (-(2 * G x))) := by
        refine setIntegral_mono_on hi.integrableOn (hw.const_mul D) hmS fun x hx => hp x ?_
        have p1 : (2 : ℝ) ^ (j + 2) ≤ 2 ^ (j + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
        have p2 : (2 : ℝ) ^ (j + 2) ≤ 2 ^ (j + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
        rcases hx with (h | h) | h
        · exact h.1
        · exact p1.trans h.1
        · exact p2.trans h.1
    _ = D * ((∫ x in shell (j + 2), (1 + G x) ^ 4 * Real.exp (-(2 * G x))) + (∫ x in shell (j + 3), (1 + G x) ^ 4 * Real.exp (-(2 * G x))) + ∫ x in shell (j + 4), (1 + G x) ^ 4 * Real.exp (-(2 * G x))) := by
        rw [integral_const_mul, setIntegral_union hd2 (shell_measurable _) ((weight_on _).union (weight_on _)) (weight_on _), setIntegral_union hd1 (shell_measurable _) (weight_on _) (weight_on _)]
    _ ≤ D * (N₀ * mass G (j + 1) + N₀ * mass G (j + 2) + N₀ * mass G (j + 3)) := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (G_shell (j + 1)) (G_shell (j + 2))) (G_shell (j + 3))) hD
    _ ≤ D * (N₀ * (R₀ * mass G (j + 3)) + N₀ * mass G (j + 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ hD
        rw [← mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hg (by unfold N₀; positivity)) le_rfl
    _ = _ := by ring

theorem lower {Φ : B → W} {a b : ℝ} (hb : 0 ≤ b) {j : ℕ} (hg : mass (G : B → ℝ) (j + 1) + mass (G : B → ℝ) (j + 2) ≤ R₀ * mass (G : B → ℝ) (j + 3))
    (hi : Integrable fun x => ‖Φ x‖ ^ 2) (hp : ∀ x ∈ shell (j + 3), Real.exp (-(2 * G x)) * (a - b * G x) ≤ ‖Φ x‖ ^ 2) : (a - b * N₀ * R₀) * mass (G : B → ℝ) (j + 3) ≤ ∫ x, ‖Φ x‖ ^ 2 := by
  have he : IntegrableOn (fun x : B => Real.exp (-(2 * G x))) (shell (j + 3)) := integrable_shell (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul G_continuousOn).neg) _
  have h1 : ∫ x in shell (j + 3), (1 + G x) ^ 4 * Real.exp (-(2 * G x)) ≤ N₀ * (R₀ * mass G (j + 3)) := by
    refine (G_shell (j + 2)).trans (mul_le_mul_of_nonneg_left ?_ (by unfold N₀; positivity))
    linarith [(mass_pos j).le]
  calc (a - b * N₀ * R₀) * mass G (j + 3) = a * mass G (j + 3) - b * (N₀ * (R₀ * mass G (j + 3))) := by ring
    _ ≤ a * mass G (j + 3) - b * ∫ x in shell (j + 3), (1 + G x) ^ 4 * Real.exp (-(2 * G x)) := by linarith [mul_le_mul_of_nonneg_left h1 hb]
    _ = ∫ x in shell (j + 3), (a * Real.exp (-(2 * G x)) - b * ((1 + G x) ^ 4 * Real.exp (-(2 * G x)))) := by
        rw [integral_sub (he.const_mul a) ((weight_on _).const_mul b), integral_const_mul, integral_const_mul]; rfl
    _ ≤ ∫ x in shell (j + 3), ‖Φ x‖ ^ 2 := by
        refine setIntegral_mono_on ((he.const_mul a).sub ((weight_on _).const_mul b)) hi.integrableOn (shell_measurable _) fun x hx => le_trans ?_ (hp x hx)
        have hG := G_nonneg x
        have h2 : G x ≤ (1 + G x) ^ 4 := by nlinarith [sq_nonneg (G x), mul_nonneg hG (sq_nonneg (G x)), sq_nonneg (G x ^ 2)]
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hb (Real.exp_pos (-(2 * G x))).le)
        linarith
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun x => sq_nonneg _)

#print axioms good_shell
#print axioms upper
#print axioms lower
end
end FCP.Exponent
