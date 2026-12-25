import ValleyEstimate
import ValleyScaling

/-! LOCAL CANDIDATE, not qualified. The function of the valley coordinate built from the valley vector. -/
set_option autoImplicit false

namespace FCP.ValleyTrial
noncomputable section
open Complex Filter Topology FCP.ValleyAlgebra FCP.ValleyVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Radial cut-off: zero for `s ≤ 1` and `s ≥ 64`, one on `[4, 16]`. -/
def bumpr (s : ℝ) : ℝ := Real.smoothTransition ((s - 1) / 3) * Real.smoothTransition ((64 - s) / 48)

def prof (θ : Fin 16 → Fin 3 → (E →L[ℂ] E)) (vac : E) (a : Fin 16) (σ : ℝ) (u : Fin 3 → ℝ) : E := ((bumpr (sz u) : ℝ) : ℂ) • vec θ vac a σ (fun A => u A / rad (sz u))

variable {θ : Fin 16 → Fin 3 → (E →L[ℂ] E)} {vac : E}

theorem sz_contDiff {n : ℕ∞} : ContDiff ℝ n sz := ContDiff.sum fun A _ => (contDiff_apply ℝ ℝ A).pow 2

theorem prof_contDiff (a : Fin 16) (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (prof θ vac a σ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) bumpr := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 3 → ℝ => ((bumpr (sz u) : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (h1.comp sz_contDiff)
  exact h2.smul (vec_contDiff a σ (f := fun u : Fin 3 → ℝ => fun A => u A / rad (sz u)) fun A => (contDiff_apply ℝ ℝ A).div (rad_contDiff.comp sz_contDiff) fun u => (rad_pos _).ne')

theorem prof_small (a : Fin 16) (σ : ℝ) (u : Fin 3 → ℝ) (h : sz u ≤ 1) : prof θ vac a σ u = 0 := by
  unfold prof bumpr; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, Complex.ofReal_zero, zero_smul]

theorem prof_large (a : Fin 16) (σ : ℝ) (u : Fin 3 → ℝ) (h : 64 ≤ sz u) : prof θ vac a σ u = 0 := by
  unfold prof bumpr; rw [Real.smoothTransition.zero_of_nonpos (x := (64 - sz u) / 48) (by linarith), mul_zero, Complex.ofReal_zero, zero_smul]

theorem prof_compact (a : Fin 16) (σ : ℝ) : HasCompactSupport (prof θ vac a σ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 3 → ℝ) 8) fun u hu => ?_
  have h : sz u < 64 := by by_contra h; exact hu (prof_large a σ u (not_lt.mp h))
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro A
  have h1 : u A ^ 2 ≤ sz u := Finset.single_le_sum (f := fun B => u B ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ A)
  exact abs_le_of_sq_le_sq (by linarith) (by norm_num)

theorem unit_direction {u : Fin 3 → ℝ} (h : 1 ≤ sz u) : (u 0 / Real.sqrt (sz u)) ^ 2 + (u 1 / Real.sqrt (sz u)) ^ 2 + (u 2 / Real.sqrt (sz u)) ^ 2 = 1 := by
  simp only [div_pow]
  rw [← add_div, ← add_div, Real.sq_sqrt (by linarith)]
  have e1 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = sz u := by unfold sz; rw [Fin.sum_univ_three]
  rw [e1, div_self (by linarith)]

/-- **The profile has all the properties needed.** -/
theorem prof_good (h : CAR θ) (hv : ∀ b A, minus θ b A vac = 0) (a : Fin 16) {σ : ℝ} (hσ : σ * σ = 1) : ∃ B, Good θ a σ B (prof θ vac a σ) := by
  have hs := prof_contDiff (θ := θ) (vac := vac) a σ
  obtain ⟨B₁, h1⟩ := hs.continuous.bounded_above_of_compact_support (prof_compact a σ)
  obtain ⟨B₂, h2⟩ := (hs.continuous_fderiv (by simp)).bounded_above_of_compact_support ((prof_compact (θ := θ) (vac := vac) a σ).fderiv ℝ)
  refine ⟨max B₁ B₂, hs, prof_small a σ, prof_large a σ, fun u => (h1 u).trans (le_max_left _ _), fun u => (h2 u).trans (le_max_right _ _), fun u hu b m hm => ?_, fun u hu => ?_⟩
  · unfold prof
    rw [map_smul, rad_eq hu, cond_vec h hv a b σ (unit_direction hu) hm, smul_zero]
  · unfold prof
    rw [map_smul, rad_eq hu, light_vec h a hσ (unit_direction hu), smul_comm]

theorem prof_norms (h : CAR θ) (hs : ∀ b A x y, inner ℂ (θ b A x) y = inner ℂ x (θ b A y)) (hv : ∀ b A, minus θ b A vac = 0) (a : Fin 16) (u : Fin 3 → ℝ) (h1 : 4 ≤ sz u) (h2 : sz u ≤ 16) :
    4 * ‖vac‖ ^ 2 ≤ ‖prof θ vac a 1 u‖ ^ 2 + ‖prof θ vac a (-1) u‖ ^ 2 := by
  have e : bumpr (sz u) = 1 := by
    unfold bumpr; rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  unfold prof
  rw [e, Complex.ofReal_one, one_smul, one_smul, rad_eq (by linarith)]
  exact vec_norms h hs hv a (unit_direction (by linarith))

/-! ### Covariance -/
section Covariance
variable {U : E →L[ℂ] E} {R : Matrix (Fin 3) (Fin 3) ℝ}

theorem sz_turn (hR : R * R.transpose = 1) (u : Fin 3 → ℝ) : sz (turn R u) = sz u := by
  have h : ∀ i j, R i 0 * R j 0 + R i 1 * R j 1 + R i 2 * R j 2 = if i = j then 1 else 0 := fun i j => by
    have h1 := congrFun (congrFun hR i) j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at h1; exact h1
  have h00 := h 0 0; have h11 := h 1 1; have h22 := h 2 2; have h01 := h 0 1; have h02 := h 0 2; have h12 := h 1 2
  simp only [ite_true, show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide, ite_false] at h00 h11 h22 h01 h02 h12
  unfold sz turn
  simp only [Fin.sum_univ_three]
  linear_combination u 0 ^ 2 * h00 + u 1 ^ 2 * h11 + u 2 ^ 2 * h22 + 2 * u 0 * u 1 * h01 + 2 * u 0 * u 2 * h02 + 2 * u 1 * u 2 * h12

theorem prof_cov (hU : ∀ b A, U * θ b A = ∑ B, (R A B : ℂ) • (θ b B * U)) (hR : R * R.transpose = 1) (hd : R.det = 1) (hvac : U vac = vac) (a : Fin 16) (σ : ℝ) (u : Fin 3 → ℝ) :
    U (prof θ vac a σ u) = prof θ vac a σ (turn R u) := by
  unfold prof
  rw [map_smul, vec_cov hU hR hd hvac, sz_turn hR]
  congr 2
  funext B; unfold turn; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun A _ => by ring

theorem cr_turn (hR : R * R.transpose = 1) (hd : R.det = 1) (u v : Fin 3 → ℝ) : cr (turn R u) (turn R v) = turn R (cr u v) := by
  have c := cofactors hR hd
  rw [Matrix.adjugate_fin_three] at c
  have c' : ∀ i j, (!![R 1 1 * R 2 2 - R 1 2 * R 2 1, -(R 0 1 * R 2 2) + R 0 2 * R 2 1, R 0 1 * R 1 2 - R 0 2 * R 1 1; -(R 1 0 * R 2 2) + R 1 2 * R 2 0, R 0 0 * R 2 2 - R 0 2 * R 2 0,
      -(R 0 0 * R 1 2) + R 0 2 * R 1 0; R 1 0 * R 2 1 - R 1 1 * R 2 0, -(R 0 0 * R 2 1) + R 0 1 * R 2 0, R 0 0 * R 1 1 - R 0 1 * R 1 0] : Matrix (Fin 3) (Fin 3) ℝ) i j = R j i :=
    fun i j => by rw [c]; rfl
  have c00 := c' 0 0; have c01 := c' 0 1; have c02 := c' 0 2; have c10 := c' 1 0; have c11 := c' 1 1; have c12 := c' 1 2; have c20 := c' 2 0; have c21 := c' 2 1; have c22 := c' 2 2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one] at c00 c01 c02 c10 c11 c12 c20 c21 c22
  funext A
  fin_cases A
  · simp [cr, turn, Fin.sum_univ_three]
    linear_combination (u 1 * v 2 - u 2 * v 1) * c00 + (u 2 * v 0 - u 0 * v 2) * c01 + (u 0 * v 1 - u 1 * v 0) * c02
  · simp [cr, turn, Fin.sum_univ_three]
    linear_combination (u 1 * v 2 - u 2 * v 1) * c10 + (u 2 * v 0 - u 0 * v 2) * c11 + (u 0 * v 1 - u 1 * v 0) * c12
  · simp [cr, turn, Fin.sum_univ_three]
    linear_combination (u 1 * v 2 - u 2 * v 1) * c20 + (u 2 * v 0 - u 0 * v 2) * c21 + (u 0 * v 1 - u 1 * v 0) * c22

omit [CompleteSpace E] in
/-- **Covariance of the trial functions.** -/
theorem trial_cov (hR : R * R.transpose = 1) (hd : R.det = 1) {Φ : (Fin 3 → ℝ) → E} (hΦ : ∀ u, U (Φ u) = Φ (turn R u)) {x y : P} (hy : ∀ i, co y i = turn R (co x i)) (n k : ℝ) :
    trial n k Φ y = U (trial n k Φ x) := by
  have h1 : pp y = pp x := by unfold pp; rw [hy]; exact sz_turn hR (co x 1)
  have h2 : zz y = zz x := by
    unfold zz
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = 1
    · simp only [ite_eq_left hi]
    · simp only [ite_eq_right hi]; rw [hy]; exact sz_turn hR (co x i)
  have h3 : cc y = cc x := by
    unfold cc
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy, hy, cr_turn hR hd]; exact sz_turn hR _
  have h4 : val n y = turn R (val n x) := by
    funext B; unfold val turn; rw [hy]; unfold turn; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ => by ring
  have h5 : amp n k y = amp n k x := by unfold amp gg; rw [h1, h2, h3]
  unfold trial
  rw [h5, h4, map_smul, hΦ]
end Covariance

#print axioms prof_good
#print axioms prof_norms
#print axioms prof_cov
#print axioms trial_cov
end
end FCP.ValleyTrial
