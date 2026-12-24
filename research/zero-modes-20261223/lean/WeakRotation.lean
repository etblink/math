import CoreEstimate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! LOCAL CANDIDATE, not qualified. If core functions `f_n` converge in `L²` to `ψ` and their charge form tends to zero, then
`ψ` is annihilated weakly by every rotation generator: `⟨J_ij φ, ψ⟩ = 0` for all test functions `φ`. Every `N`, every algebra
datum, every `i ≠ j`; no gauge condition. No group action, no existence, no spectrum. -/
set_option autoImplicit false

namespace FCP.WeakRotation
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.CoreEstimate

variable {N : ℕ}

/-! ### An explicit radial cut-off. -/

/-- `1` for `h|x|² ≤ 1`, `0` for `h|x|² ≥ 2`. -/
def radialCutoff (N : ℕ) (h : ℝ) (x : Boson N) : ℝ := Real.smoothTransition (2 - h * ‖x‖ ^ 2)

theorem radialCutoff_smooth (h : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialCutoff N h) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

theorem radialCutoff_abs_le (h : ℝ) (x : Boson N) : |radialCutoff N h x| ≤ 1 := by
  exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le (Real.smoothTransition.le_one _)

theorem radialCutoff_one {h : ℝ} {x : Boson N} (hx : h * ‖x‖ ^ 2 ≤ 1) : radialCutoff N h x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem radialCutoff_radius {h : ℝ} (hh : 0 < h) (x : Boson N) (hx : radialCutoff N h x ≠ 0) : ‖x‖ ≤ Real.sqrt (2 / h) := by
  refine Real.le_sqrt_of_sq_le ?_
  by_contra hc
  push Not at hc
  rw [div_lt_iff₀ hh] at hc
  exact hx (Real.smoothTransition.zero_of_nonpos (by linarith))

theorem radialCutoff_gradient (h : ℝ) (x : Boson N) : cutoffGradient (radialCutoff N h) x =
    (deriv Real.smoothTransition (2 - h * ‖x‖ ^ 2) * -(2 * h)) • x := by
  have h1 : HasFDerivAt (fun y : Boson N => 2 - h * ‖y‖ ^ 2) (-(h • (2 • innerSL ℝ x))) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul h).const_sub 2
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - h * ‖x‖ ^ 2)) (2 - h * ‖x‖ ^ 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have h3 := (h2.comp_hasFDerivAt x h1).fderiv
  apply PiLp.ext
  intro p
  change fderiv ℝ (radialCutoff N h) x (EuclideanSpace.single p 1) = _
  have h4 : fderiv ℝ (radialCutoff N h) x = _ := h3
  rw [h4]
  have h5 : inner ℝ x (EuclideanSpace.single p (1 : ℝ)) = x p := by
    rw [EuclideanSpace.inner_single_right]; simp
  simp only [_root_.smul_apply, _root_.neg_apply, innerSL_apply_apply, h5, PiLp.smul_apply,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem radialCutoff_radial (h : ℝ) : Radial (radialCutoff N h) := ⟨_, radialCutoff_gradient h⟩

theorem transition_deriv_zero_left {t : ℝ} (ht : t < 0) : deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds ht] with s hs using Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

theorem transition_deriv_zero_right {t : ℝ} (ht : 1 < t) : deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using Real.smoothTransition.one_of_one_le (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

theorem radialCutoff_gradient_zero {h : ℝ} {x : Boson N} (hx : h * ‖x‖ ^ 2 < 1) :
    cutoffGradient (radialCutoff N h) x = 0 := by
  rw [radialCutoff_gradient, transition_deriv_zero_right (by linarith), zero_mul, zero_smul]

/-- `|x| |∇χ_h|` is bounded independently of `h`. -/
theorem radialCutoff_scale_bound (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → ∀ x : Boson N,
    ‖x‖ * ‖cutoffGradient (radialCutoff N h) x‖ ≤ K := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨4 * max C 0, by positivity, fun h hh x => ?_⟩
  rw [radialCutoff_gradient, norm_smul, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * h)]
  have e : ‖x‖ * (‖deriv Real.smoothTransition (2 - h * ‖x‖ ^ 2)‖ * (2 * h) * ‖x‖) =
      2 * (h * ‖x‖ ^ 2) * ‖deriv Real.smoothTransition (2 - h * ‖x‖ ^ 2)‖ := by ring
  rw [e]
  by_cases h0 : 2 - h * ‖x‖ ^ 2 < 0
  · rw [transition_deriv_zero_left h0, norm_zero, mul_zero]; positivity
  by_cases h1 : 1 < 2 - h * ‖x‖ ^ 2
  · rw [transition_deriv_zero_right h1, norm_zero, mul_zero]; positivity
  push Not at h0 h1
  have b := (hC _ ⟨h0, h1⟩).trans (le_max_left C 0)
  have hp : 0 ≤ h * ‖x‖ ^ 2 := by positivity
  calc _ ≤ 2 * 2 * max C 0 := mul_le_mul (by linarith) b (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-! ### The limit. -/

theorem core_bounded_support (f : SmoothCore N) : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, f x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun x hx => (hR x (subset_tsupport _ hx)).trans (le_max_left _ _)⟩

/-- For one approximant: with `χ_h = 1` near the supports of `φ` and `g`,
`|⟨J φ, f⟩| ≤ ‖φ‖ (K ‖f - g‖ + √2 √(2/h) q(f)^{1/2})`. -/
theorem weak_bound (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h)
    (hKb : ∀ x : Boson N, ‖x‖ * ‖cutoffGradient (radialCutoff N h) x‖ ≤ K) (φ g f : SmoothCore N)
    (hφ : ∀ x, φ x ≠ 0 → h * ‖x‖ ^ 2 < 1) (hg : ∀ x, g x ≠ 0 → h * ‖x‖ ^ 2 < 1) :
    ‖inner ℂ (coreToL2 (FCP.CoreRotation.rotation M i j φ)) (coreToL2 f)‖ ≤
      ‖coreToL2 φ‖ * (K * ‖coreToL2 f - coreToL2 g‖ + Real.sqrt 2 * Real.sqrt (2 / h) * Real.sqrt (M.coreForm f)) := by
  let χ := radialCutoff N h
  have hχ := radialCutoff_smooth (N := N) h
  have e1 : realCutoff χ hχ φ = φ := by
    apply DFunLike.ext
    intro x
    change (χ x : ℂ) • φ x = φ x
    by_cases h0 : φ x = 0
    · rw [h0, smul_zero]
    · rw [show χ x = 1 from radialCutoff_one (hφ x h0).le, Complex.ofReal_one, one_smul]
  have e2 : inner ℂ (coreToL2 (FCP.CoreRotation.rotation M i j φ)) (coreToL2 f) =
      inner ℂ (coreToL2 φ) (coreToL2 (realCutoff χ hχ (FCP.CoreRotation.rotation M i j f))) := by
    rw [FCP.MultiplierSize.rotation_symmetric M hij, ← realCutoff_symmetric χ hχ, e1]
  have hG : ∀ x, ‖x‖ * ‖cutoffGradient χ x‖ * ‖f x‖ ≤ ‖((K : ℂ) • (f - g)) x‖ := fun x => by
    change _ ≤ ‖(K : ℂ) • (f x - g x)‖
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hK]
    by_cases h0 : g x = 0
    · rw [h0, sub_zero]
      exact mul_le_mul_of_nonneg_right (hKb x) (norm_nonneg _)
    · rw [show cutoffGradient χ x = 0 from radialCutoff_gradient_zero (hg x h0), norm_zero, mul_zero, zero_mul]
      positivity
  have est := cutoff_estimate M hij χ hχ (radialCutoff_radial h) (Real.sqrt (2 / h)) (Real.sqrt_nonneg _)
    (radialCutoff_abs_le h) (radialCutoff_radius hh) f ((K : ℂ) • (f - g)) hG
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hK, map_sub] at est
  rw [e2]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left est (norm_nonneg _))

/-- **Weak rotation invariance.** `f_n → ψ` in `L²` and `q(f_n) → 0` imply `⟨J_ij φ, ψ⟩ = 0` for every test function. -/
theorem weak_rotation_zero (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (ψ : FullL2 N) (f : ℕ → SmoothCore N)
    (hf : Tendsto (fun n => coreToL2 (f n)) atTop (𝓝 ψ)) (hq : Tendsto (fun n => M.coreForm (f n)) atTop (𝓝 0))
    (φ : SmoothCore N) : inner ℂ (coreToL2 (FCP.CoreRotation.rotation M i j φ)) ψ = 0 := by
  obtain ⟨K, hK, hKb⟩ := radialCutoff_scale_bound N
  have bound : ∀ ε : ℝ, 0 < ε → ‖inner ℂ (coreToL2 (FCP.CoreRotation.rotation M i j φ)) ψ‖ ≤ ‖coreToL2 φ‖ * (K * ε) := by
    intro ε hε
    obtain ⟨g, hg⟩ := (coreToL2_dense (N := N)).exists_dist_lt ψ hε
    obtain ⟨R1, h1, s1⟩ := core_bounded_support φ
    obtain ⟨R2, h2, s2⟩ := core_bounded_support g
    let R := max R1 R2
    let h : ℝ := 1 / (R ^ 2 + 1)
    have hh : 0 < h := by positivity
    have small : ∀ x : Boson N, ‖x‖ ≤ R → h * ‖x‖ ^ 2 < 1 := fun x hx => by
      have a : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      rw [one_div_mul_eq_div, div_lt_one (by positivity)]
      linarith
    have ev := fun n => weak_bound M hij K hK h hh (hKb h hh) φ g (f n)
      (fun x hx => small x ((s1 x hx).trans (le_max_left _ _))) (fun x hx => small x ((s2 x hx).trans (le_max_right _ _)))
    have l1 : Tendsto (fun n => ‖inner ℂ (coreToL2 (FCP.CoreRotation.rotation M i j φ)) (coreToL2 (f n))‖) atTop
        (𝓝 ‖inner ℂ (coreToL2 (FCP.CoreRotation.rotation M i j φ)) ψ‖) := (tendsto_const_nhds.inner hf).norm
    have l2 : Tendsto (fun n => ‖coreToL2 φ‖ * (K * ‖coreToL2 (f n) - coreToL2 g‖ +
        Real.sqrt 2 * Real.sqrt (2 / h) * Real.sqrt (M.coreForm (f n)))) atTop
        (𝓝 (‖coreToL2 φ‖ * (K * ‖ψ - coreToL2 g‖ + Real.sqrt 2 * Real.sqrt (2 / h) * Real.sqrt 0))) :=
      (((hf.sub_const _).norm.const_mul K).add (hq.sqrt.const_mul _)).const_mul _
    refine (le_of_tendsto_of_tendsto' l1 l2 ev).trans ?_
    rw [Real.sqrt_zero, mul_zero, add_zero]
    rw [dist_eq_norm] at hg
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg.le hK) (norm_nonneg _)
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ => ?_)
  have hC : 0 ≤ ‖coreToL2 φ‖ * K := mul_nonneg (norm_nonneg _) hK
  refine (bound (δ / (‖coreToL2 φ‖ * K + 1)) (by positivity)).trans ?_
  rw [zero_add, ← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- The same for points `(ψ, 0)` of the closed graph of all sixteen charges. -/
theorem closedGraph_weak_rotation_zero (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (ψ : FullL2 N)
    (hψ : (ψ, (0 : SpinIndex → FullL2 N)) ∈ M.fullClosedGraph) (φ : SmoothCore N) :
    inner ℂ (coreToL2 (FCP.CoreRotation.rotation M i j φ)) ψ = 0 := by
  have h1 : (ψ, (0 : SpinIndex → FullL2 N)) ∈ closure (M.fullCoreGraph : Set (FullL2 N × (SpinIndex → FullL2 N))) := hψ
  obtain ⟨p, hp, hl⟩ := mem_closure_iff_seq_limit.mp h1
  choose f hf using hp
  have hfst : Tendsto (fun n => coreToL2 (f n)) atTop (𝓝 ψ) := by
    refine ((continuous_fst.tendsto _).comp hl).congr fun n => ?_
    exact (congrArg Prod.fst (hf n)).symm
  have hsnd : ∀ α, Tendsto (fun n => coreToL2 (M.charge α (f n))) atTop (𝓝 0) := fun α => by
    refine ((((continuous_apply α).comp continuous_snd).tendsto _).comp hl).congr fun n => ?_
    exact (congrArg (fun q : FullL2 N × (SpinIndex → FullL2 N) => q.2 α) (hf n)).symm
  refine weak_rotation_zero M hij ψ f hfst ?_ φ
  have h2 : Tendsto (fun n => (1 / 16 : ℝ) * ∑ α, ‖coreToL2 (M.charge α (f n))‖ ^ 2) atTop
      (𝓝 ((1 / 16 : ℝ) * ∑ _α : SpinIndex, ‖(0 : FullL2 N)‖ ^ 2)) :=
    (tendsto_finsetSum _ fun α _ => (hsnd α).norm.pow 2).const_mul _
  simpa [coreForm] using h2

#print axioms radialCutoff_scale_bound
#print axioms weak_rotation_zero
#print axioms closedGraph_weak_rotation_zero
end
end FCP.WeakRotation
