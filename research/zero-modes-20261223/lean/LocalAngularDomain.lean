import WeakRotation

/-! LOCAL CANDIDATE, not qualified. Two consequences of the cut-off estimate, for every `N`, algebra datum and pair `i ≠ j`.

1. For every point `(ψ, y)` of the closed graph of the sixteen charges, `χ J_ij ψ` exists in `L²` (weakly) and obeys the same bound
   as on the core. No projection to rotation types, gauge condition or regularity is used.
2. For a bounded sequence of core functions whose charge form tends to zero, `⟨J_ij φ, f_n⟩ → 0`. No convergence of `f_n` is assumed.

Nothing here about existence of zero modes, spectrum or gaps. -/
set_option autoImplicit false

namespace FCP.LocalAngularDomain
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.CoreEstimate FCP.WeakRotation

variable {N : ℕ}

/-- The estimate with a uniform bound `|x| |∇χ| ≤ K`. -/
theorem uniform_estimate (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (χ : Boson N → ℝ)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hr : Radial χ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (h1 : ∀ x, |χ x| ≤ 1)
    (hρ : ∀ x, χ x ≠ 0 → ‖x‖ ≤ ρ) (K : ℝ) (hK : 0 ≤ K) (hKb : ∀ x, ‖x‖ * ‖cutoffGradient χ x‖ ≤ K) (f : SmoothCore N) :
    ‖coreToL2 (realCutoff χ hχ (FCP.CoreRotation.rotation M i j f))‖ ≤
      K * ‖coreToL2 f‖ + Real.sqrt 2 * ρ * Real.sqrt (M.coreForm f) := by
  have h := cutoff_estimate M hij χ hχ hr ρ hρ0 h1 hρ f ((K : ℂ) • f) fun x => by
    change _ ≤ ‖(K : ℂ) • f x‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right (hKb x) (norm_nonneg _)
  rwa [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hK] at h

/-- **Extension to the closed graph.** `w` is `χ J_ij ψ` in the weak sense. -/
theorem closedGraph_cutoff_rotation (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (χ : Boson N → ℝ)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hr : Radial χ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (h1 : ∀ x, |χ x| ≤ 1)
    (hρ : ∀ x, χ x ≠ 0 → ‖x‖ ≤ ρ) (K : ℝ) (hK : 0 ≤ K) (hKb : ∀ x, ‖x‖ * ‖cutoffGradient χ x‖ ≤ K)
    (p : FullL2 N × (SpinIndex → FullL2 N)) (hp : p ∈ M.fullClosedGraph) :
    ∃ w : FullL2 N, (∀ φ : SmoothCore N,
        inner ℂ (coreToL2 (FCP.CoreRotation.rotation M i j (realCutoff χ hχ φ))) p.1 = inner ℂ (coreToL2 φ) w) ∧
      ‖w‖ ≤ K * ‖p.1‖ + Real.sqrt 2 * ρ * Real.sqrt ((1 / 16 : ℝ) * ∑ α, ‖p.2 α‖ ^ 2) := by
  obtain ⟨q, hq, hl⟩ := mem_closure_iff_seq_limit.mp
    (show p ∈ closure (M.fullCoreGraph : Set (FullL2 N × (SpinIndex → FullL2 N))) from hp)
  choose f hf using hq
  have l1 : Tendsto (fun n => coreToL2 (f n)) atTop (𝓝 p.1) :=
    ((continuous_fst.tendsto _).comp hl).congr fun n => (congrArg Prod.fst (hf n)).symm
  have l2 : ∀ α, Tendsto (fun n => coreToL2 (M.charge α (f n))) atTop (𝓝 (p.2 α)) := fun α =>
    ((((continuous_apply α).comp continuous_snd).tendsto _).comp hl).congr fun n =>
      (congrArg (fun q : FullL2 N × (SpinIndex → FullL2 N) => q.2 α) (hf n)).symm
  let u : ℕ → FullL2 N := fun n => coreToL2 (realCutoff χ hχ (FCP.CoreRotation.rotation M i j (f n)))
  -- the estimate applied to differences makes `u` a Cauchy sequence
  have hdiff : ∀ n m, dist (u n) (u m) ≤ K * dist (coreToL2 (f n)) (coreToL2 (f m)) +
      Real.sqrt 2 * ρ * Real.sqrt ((1 / 16 : ℝ) * ∑ α, dist (coreToL2 (M.charge α (f n))) (coreToL2 (M.charge α (f m))) ^ 2) :=
    fun n m => by
      have h := uniform_estimate M hij χ hχ hr ρ hρ0 h1 hρ K hK hKb (f n - f m)
      simpa only [coreForm, map_sub, dist_eq_norm] using h
  have hcauchy : CauchySeq u := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have c1 := cauchySeq_iff_tendsto_dist_atTop_0.mp l1.cauchySeq
    have c2 := fun α => cauchySeq_iff_tendsto_dist_atTop_0.mp (l2 α).cauchySeq
    refine squeeze_zero (fun _ => dist_nonneg) (fun a => hdiff a.1 a.2) ?_
    have h := (c1.const_mul K).add (((tendsto_finsetSum Finset.univ fun α _ => (c2 α).pow 2).const_mul (1 / 16 : ℝ)).sqrt.const_mul
      (Real.sqrt 2 * ρ))
    simpa using h
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨w, fun φ => ?_, ?_⟩
  · refine tendsto_nhds_unique ((tendsto_const_nhds (x := coreToL2 (FCP.CoreRotation.rotation M i j (realCutoff χ hχ φ)))).inner l1)
      (((tendsto_const_nhds (x := coreToL2 φ)).inner hw).congr fun n => ?_)
    rw [rotation_realCutoff M i j χ hχ hr, realCutoff_symmetric χ hχ, FCP.MultiplierSize.rotation_symmetric M hij,
      rotation_realCutoff M i j χ hχ hr]
  · have r := (l1.norm.const_mul K).add (((tendsto_finsetSum Finset.univ fun α _ => (l2 α).norm.pow 2).const_mul
      (1 / 16 : ℝ)).sqrt.const_mul (Real.sqrt 2 * ρ))
    exact le_of_tendsto_of_tendsto' hw.norm r fun n => uniform_estimate M hij χ hχ hr ρ hρ0 h1 hρ K hK hKb (f n)

/-! ### A cut-off with small logarithmic slope. -/

/-- `1` for `h log(1 + |x|²) ≤ 1`, `0` for `h log(1 + |x|²) ≥ 2`. -/
def logCutoff (N : ℕ) (h : ℝ) (x : Boson N) : ℝ := Real.smoothTransition (2 - h * Real.log (1 + ‖x‖ ^ 2))

theorem one_add_pos (x : Boson N) : 0 < 1 + ‖x‖ ^ 2 := by positivity

theorem logCutoff_smooth (h : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logCutoff N h) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
    ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun x => (one_add_pos x).ne')))

theorem logCutoff_gradient (h : ℝ) (x : Boson N) : cutoffGradient (logCutoff N h) x =
    (deriv Real.smoothTransition (2 - h * Real.log (1 + ‖x‖ ^ 2)) * -(2 * h / (1 + ‖x‖ ^ 2))) • x := by
  have h1 : HasFDerivAt (fun y : Boson N => 2 - h * Real.log (1 + ‖y‖ ^ 2))
      (-(h • ((1 + ‖x‖ ^ 2)⁻¹ • (2 • innerSL ℝ x)))) x :=
    ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).log (one_add_pos x).ne').const_mul h).const_sub 2
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - h * Real.log (1 + ‖x‖ ^ 2)))
      (2 - h * Real.log (1 + ‖x‖ ^ 2)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have h4 : fderiv ℝ (logCutoff N h) x = _ := (h2.comp_hasFDerivAt x h1).fderiv
  apply PiLp.ext
  intro p
  change fderiv ℝ (logCutoff N h) x (EuclideanSpace.single p 1) = _
  rw [h4]
  have h5 : inner ℝ x (EuclideanSpace.single p (1 : ℝ)) = x p := by
    rw [EuclideanSpace.inner_single_right]; simp
  simp only [_root_.smul_apply, _root_.neg_apply, innerSL_apply_apply, h5, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem transition_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases h0 : t < 0
  · rw [transition_deriv_zero_left h0, norm_zero]; exact le_max_right _ _
  by_cases h1 : 1 < t
  · rw [transition_deriv_zero_right h1, norm_zero]; exact le_max_right _ _
  exact (hC t ⟨not_lt.mp h0, not_lt.mp h1⟩).trans (le_max_left _ _)

theorem logCutoff_slope {C : ℝ} (hC : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C) {h : ℝ} (hh : 0 < h) (x : Boson N) :
    ‖x‖ * ‖cutoffGradient (logCutoff N h) x‖ ≤ C * (2 * h) := by
  have hp := one_add_pos x
  rw [logCutoff_gradient, norm_smul, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * h / (1 + ‖x‖ ^ 2))]
  have e : ‖x‖ * (‖deriv Real.smoothTransition (2 - h * Real.log (1 + ‖x‖ ^ 2))‖ * (2 * h / (1 + ‖x‖ ^ 2)) * ‖x‖) =
      ‖deriv Real.smoothTransition (2 - h * Real.log (1 + ‖x‖ ^ 2))‖ * (2 * h * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) := by ring
  have l : ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤ 1 := by rw [div_le_one hp]; linarith
  rw [e]
  exact mul_le_mul (hC _) (mul_le_of_le_one_right (by positivity) l) (by positivity) ((norm_nonneg _).trans (hC 0))

theorem logCutoff_radius {h : ℝ} (hh : 0 < h) (x : Boson N) (hx : logCutoff N h x ≠ 0) : ‖x‖ ≤ Real.sqrt (Real.exp (2 / h)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : h * Real.log (1 + ‖x‖ ^ 2) < 2 := by
    by_contra hc
    exact hx (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.mp hc]))
  have h2 : Real.log (1 + ‖x‖ ^ 2) < 2 / h := by rw [lt_div_iff₀ hh]; linarith
  have h3 := (Real.log_lt_iff_lt_exp (one_add_pos x)).mp h2
  linarith

/-- **Bounded sequences.** `‖f_n‖ ≤ B` and `q(f_n) → 0` imply `⟨J_ij φ, f_n⟩ → 0` for every test function. -/
theorem bounded_weak_rotation (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (f : ℕ → SmoothCore N) (B : ℝ)
    (hB : ∀ n, ‖coreToL2 (f n)‖ ≤ B) (hq : Tendsto (fun n => M.coreForm (f n)) atTop (𝓝 0)) (φ : SmoothCore N) :
    Tendsto (fun n => inner ℂ (coreToL2 (FCP.CoreRotation.rotation M i j φ)) (coreToL2 (f n))) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := transition_deriv_bound
  obtain ⟨R, hR0, hR⟩ := core_bounded_support φ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have bound : ∀ h : ℝ, 0 < h → h * Real.log (1 + R ^ 2) ≤ 1 → ∀ n,
      ‖inner ℂ (coreToL2 (FCP.CoreRotation.rotation M i j φ)) (coreToL2 (f n))‖ ≤ ‖coreToL2 φ‖ *
        (C * (2 * h) * B + Real.sqrt 2 * Real.sqrt (Real.exp (2 / h)) * Real.sqrt (M.coreForm (f n))) := fun h hh hs n => by
    have hχ := logCutoff_smooth (N := N) h
    have e1 : realCutoff (logCutoff N h) hχ φ = φ := by
      apply DFunLike.ext
      intro x
      change (logCutoff N h x : ℂ) • φ x = φ x
      by_cases h0 : φ x = 0
      · rw [h0, smul_zero]
      · have a : h * Real.log (1 + ‖x‖ ^ 2) ≤ 1 := by
          refine (mul_le_mul_of_nonneg_left (Real.log_le_log (one_add_pos x) ?_) hh.le).trans hs
          have := pow_le_pow_left₀ (norm_nonneg _) (hR x h0) 2
          linarith
        rw [show logCutoff N h x = 1 from Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one, one_smul]
    have e2 : inner ℂ (coreToL2 (FCP.CoreRotation.rotation M i j φ)) (coreToL2 (f n)) =
        inner ℂ (coreToL2 φ) (coreToL2 (realCutoff (logCutoff N h) hχ (FCP.CoreRotation.rotation M i j (f n)))) := by
      rw [FCP.MultiplierSize.rotation_symmetric M hij, ← realCutoff_symmetric (logCutoff N h) hχ, e1]
    have est := uniform_estimate M hij (logCutoff N h) hχ ⟨_, logCutoff_gradient h⟩ _ (Real.sqrt_nonneg _)
      (fun x => (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _))
      (logCutoff_radius hh) (C * (2 * h)) (by positivity) (logCutoff_slope hC hh) (f n)
    rw [e2]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (est.trans ?_) (norm_nonneg _))
    gcongr
    exact hB n
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L := Real.log (1 + R ^ 2)
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith)
  let S := ‖coreToL2 φ‖ * (C * 2 * B)
  have hS : 0 ≤ S := by positivity
  let h := min (1 / (L + 1)) (ε / (2 * (S + 1)))
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hs : h * L ≤ 1 := by
    calc h * L ≤ 1 / (L + 1) * L := mul_le_mul_of_nonneg_right (min_le_left _ _) hL
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
  have hsmall : S * h < ε / 2 + 0 := by
    have : S * h ≤ S * (ε / (2 * (S + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hS
    refine this.trans_lt ?_
    rw [add_zero, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have l2 : Tendsto (fun n => ‖coreToL2 φ‖ * (Real.sqrt 2 * Real.sqrt (Real.exp (2 / h)) * Real.sqrt (M.coreForm (f n)))) atTop
      (𝓝 0) := by
    have := (hq.sqrt.const_mul (Real.sqrt 2 * Real.sqrt (Real.exp (2 / h)))).const_mul ‖coreToL2 φ‖
    simpa using this
  obtain ⟨n₀, hn⟩ := (Metric.tendsto_atTop.mp l2) (ε / 2) (by positivity)
  refine ⟨n₀, fun n hge => ?_⟩
  rw [dist_zero_right]
  have a := bound h hh hs n
  have b := (le_abs_self _).trans_lt (by simpa only [dist_zero_right, Real.norm_eq_abs] using hn n hge)
  calc _ ≤ _ := a
    _ = S * h + ‖coreToL2 φ‖ * (Real.sqrt 2 * Real.sqrt (Real.exp (2 / h)) * Real.sqrt (M.coreForm (f n))) := by simp only [S]; ring
    _ < ε := by linarith

#print axioms closedGraph_cutoff_rotation
#print axioms bounded_weak_rotation
end
end FCP.LocalAngularDomain
