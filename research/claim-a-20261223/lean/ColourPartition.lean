import ColourNet
import AngularCutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! LOCAL CANDIDATE, not qualified. A finite smooth partition `Σ χ_i² = 1` of `ℝ^{9×3}` into colour cones and an outer region.

All functions are `X (x / √(1 + |x|²))` with `X` smooth, so their gradients are bounded, and all depend on `x` only through `xᵀx`.
`χ_j` is supported in the cone `|y| ≤ η |u|` around a colour direction; on the support of the last function `V(x) ≥ e₀ |x|⁴` once `|x| ≥ ρ`. -/
set_option autoImplicit false

namespace FCP.ColourPartition
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.FrameField FCP.ValleyForm FCP.ColourNet FCP.AngularCutoff
open OpenPartialHomeomorph (univUnitBall)

section Ball
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ball_apply (x : E) : (univUnitBall : E → E) x = (√(1 + ‖x‖ ^ 2))⁻¹ • x := rfl

/-- The retraction onto the ball has derivative of norm at most two. -/
theorem ball_fderiv_le (x : E) : ‖fderiv ℝ (univUnitBall : E → E) x‖ ≤ 2 := by
  have hp : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  set s : ℝ := (√(1 + ‖x‖ ^ 2))⁻¹ with hs
  have hs0 : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have hs2 : s ^ 2 * (1 + ‖x‖ ^ 2) = 1 := by rw [hs, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have h1 : HasFDerivAt (fun y : E => 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h2 := (((Real.hasDerivAt_sqrt hp.ne').inv (Real.sqrt_ne_zero'.mpr hp)).comp_hasFDerivAt x h1).smul (hasFDerivAt_id x)
  have h3 : HasFDerivAt (univUnitBall : E → E) _ x := h2
  rw [h3.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have h4 : |inner ℝ x v| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
  have hsq : √(1 + ‖x‖ ^ 2) ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt hp.le
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg ‖x‖, mul_nonneg (sq_nonneg s) (sq_nonneg ‖x‖)]
  have e : ∀ w : E, w = s • v + (-(s ^ 3) * inner ℝ x v) • x → ‖w‖ ≤ 2 * ‖v‖ := fun w hw => by
    rw [hw]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0, abs_mul, abs_neg, abs_of_pos (pow_pos hs0 3)]
    have h5 : s ^ 3 * |inner ℝ x v| * ‖x‖ ≤ s * (s ^ 2 * ‖x‖ ^ 2) * ‖v‖ := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (pow_pos hs0 3).le) (norm_nonneg x)
      refine this.trans (le_of_eq (by ring))
    have h6 : s * (s ^ 2 * ‖x‖ ^ 2) ≤ 1 := by
      have : s ^ 2 * ‖x‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
      nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg ‖x‖)]
    have h7 := mul_le_mul_of_nonneg_right h6 (norm_nonneg v)
    have h8 := mul_le_mul_of_nonneg_right hs1 (norm_nonneg v)
    linarith
  refine e _ ?_
  have k : ∀ q I : ℝ, q ≠ 0 → -(1 / (2 * q)) / q ^ 2 * (2 * I) = -(q⁻¹ ^ 3) * I := fun q I hq => by field_simp
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, id,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  rw [k _ _ (Real.sqrt_ne_zero'.mpr hp)]
  rfl
end Ball

section Gradient
variable {N : ℕ}

theorem gradient_le (χ : Boson N → ℝ) (x : Boson N) : ‖cutoffGradient χ x‖ ≤ ‖fderiv ℝ χ x‖ := by
  set g := cutoffGradient χ x with hg
  have h1 : fderiv ℝ χ x g = ‖g‖ ^ 2 := by
    have e : g = ∑ p, g p • EuclideanSpace.single p (1 : ℝ) := by
      apply PiLp.ext; intro q
      simp [Pi.single_apply]
    nth_rewrite 1 [e]
    rw [map_sum, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, smul_eq_mul, sq]; rfl
  by_cases h0 : ‖g‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hp : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h2 := (le_abs_self _).trans ((fderiv ℝ χ x).le_opNorm g)
    rw [h1, sq] at h2
    exact le_of_mul_le_mul_right h2 hp

/-- A smooth function of the retracted point has bounded gradient. -/
theorem gradient_bounded {X : Boson N → ℝ} (hX : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖cutoffGradient (fun y => X (univUnitBall y)) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Boson N) 1).exists_bound_of_continuousOn (hX.continuous_fderiv (by simp)).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨C * 2, by positivity, fun x => (gradient_le _ x).trans ?_⟩
  have h : fderiv ℝ (fun y => X (univUnitBall y)) x = (fderiv ℝ X (univUnitBall x)).comp (fderiv ℝ (univUnitBall : Boson N → Boson N) x) :=
    fderiv_comp x (hX.differentiable (by simp) _)
      ((OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable (by simp) x)
  rw [h]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC _ ?_) (ball_fderiv_le x) (norm_nonneg _) hC0)
  have h2 : (univUnitBall : Boson N → Boson N) x ∈ Metric.ball (0 : Boson N) 1 := univUnitBall.map_source (Set.mem_univ x)
  exact Metric.ball_subset_closedBall h2
end Gradient

section Weights
variable {m : ℕ} (β γ : ℝ)

/-- Zero up to `β`, one from `γ`. -/
def step (s : ℝ) : ℝ := Real.smoothTransition ((s - β) / (γ - β))

def raw (t : Fin m → ℝ) : Option (Fin m) → ℝ
  | none => ∏ j, (1 - step β γ (t j))
  | some j => step β γ (t j)

def total (t : Fin m → ℝ) : ℝ := ∑ i, raw β γ t i ^ 2

/-- The normalised weights. -/
def weight (i : Option (Fin m)) (t : Fin m → ℝ) : ℝ := raw β γ t i / √(total β γ t)

theorem total_pos (t : Fin m → ℝ) : 0 < total β γ t := by
  by_contra h
  have h0 : total β γ t = 0 := le_antisymm (not_lt.mp h) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h1 : ∀ i, raw β γ t i = 0 := fun i => pow_eq_zero_iff two_ne_zero |>.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h0 i (Finset.mem_univ i))
  have h2 : raw β γ t none = 1 := Finset.prod_eq_one fun j _ => by
    have : step β γ (t j) = 0 := h1 (some j)
    rw [this, sub_zero]
  exact one_ne_zero (h2.symm.trans (h1 none))

theorem weight_sum (t : Fin m → ℝ) : ∑ i, weight β γ i t ^ 2 = 1 := by
  simp only [weight, div_pow, Real.sq_sqrt (total_pos β γ t).le, ← Finset.sum_div]
  exact div_self (total_pos β γ t).ne'

theorem step_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (step β γ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem raw_contDiff (i : Option (Fin m)) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : Fin m → ℝ => raw β γ t i) := by
  cases i with
  | none => exact contDiff_prod fun j _ => contDiff_const.sub ((step_contDiff β γ).comp (contDiff_apply ℝ ℝ j))
  | some j => exact (step_contDiff β γ).comp (contDiff_apply ℝ ℝ j)

theorem weight_contDiff (i : Option (Fin m)) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (weight β γ i) :=
  (raw_contDiff β γ i).div ((ContDiff.sum fun j _ => (raw_contDiff β γ j).pow 2).sqrt fun t => (total_pos β γ t).ne')
    fun t => (Real.sqrt_pos.mpr (total_pos β γ t)).ne'

variable {β γ}

theorem weight_some (h : β < γ) {t : Fin m → ℝ} {j : Fin m} (hw : weight β γ (some j) t ≠ 0) : β < t j := by
  by_contra h1
  refine hw ?_
  have : raw β γ t (some j) = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [weight, this, zero_div]

theorem weight_none (h : β < γ) {t : Fin m → ℝ} (hw : weight β γ none t ≠ 0) (j : Fin m) : t j < γ := by
  by_contra h1
  refine hw ?_
  have h2 : step β γ (t j) = 1 := Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
  have : raw β γ t none = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h2, sub_self])
  rw [weight, this, zero_div]
end Weights

section Cells
variable {m : ℕ} (β γ : ℝ) (n : Fin m → Fin 3 → ℝ)

/-- The partition functions. -/
def cell (i : Option (Fin m)) (x : Boson 2) : ℝ := weight β γ i fun j => ‖along (n j) (univUnitBall x)‖ ^ 2

theorem along_sq_contDiff (v : Fin 3 → ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Boson 2 => ‖along v z‖ ^ 2) := by
  simp only [along_sq]
  exact ContDiff.sum fun j _ => (ContDiff.sum fun b _ => (EuclideanSpace.proj (𝕜 := ℝ) (j, b) : Boson 2 →L[ℝ] ℝ).contDiff.mul contDiff_const).pow 2

theorem model_contDiff (i : Option (Fin m)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Boson 2 => weight β γ i fun j => ‖along (n j) z‖ ^ 2) :=
  (weight_contDiff β γ i).comp (contDiff_pi.mpr fun j => along_sq_contDiff (n j))

theorem cell_contDiff (i : Option (Fin m)) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cell β γ n i) :=
  (model_contDiff β γ n i).comp OpenPartialHomeomorph.contDiff_univUnitBall

theorem cell_sum (x : Boson 2) : ∑ i, cell β γ n i x ^ 2 = 1 := weight_sum β γ _

theorem along_ball (v : Fin 3 → ℝ) (x : Boson 2) : ‖along v (univUnitBall x)‖ ^ 2 = ‖along v x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
  have hp : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  rw [ball_apply, along_sq, along_sq, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∑ b, ((√(1 + ‖x‖ ^ 2))⁻¹ • x) (j, b) * v b = (√(1 + ‖x‖ ^ 2))⁻¹ * ∑ b, x (j, b) * v b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  rw [e, mul_pow, inv_pow, Real.sq_sqrt hp.le, div_eq_inv_mul]

/-- `vᵀ G v / (1 + tr G)`. -/
def ratio (v : Fin 3 → ℝ) (G : ColorIndex 2 → ColorIndex 2 → ℝ) : ℝ :=
  (∑ b : Fin 3, ∑ c : Fin 3, v b * v c * G b c) / (1 + ∑ b : Fin 3, G b b)

theorem trace_gram (x : Boson 2) : ∑ b : Fin 3, gram x b b = ‖x‖ ^ 2 := by
  rw [norm_rows, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => (sq _).symm

theorem ratio_gram (v : Fin 3 → ℝ) (x : Boson 2) : ratio v (gram x) = ‖along v (univUnitBall x)‖ ^ 2 := by
  have h : ∑ b : Fin 3, ∑ c : Fin 3, v b * v c * gram x b c = ‖along v x‖ ^ 2 := by
    have e : ∀ X : Fin 9 → Fin 3 → ℝ, ∑ b, ∑ c, v b * v c * ∑ k, X k b * X k c = ∑ k, (∑ b, X k b * v b) ^ 2 := fun X => by
      simp only [Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [along_sq]; exact e fun j b => x (j, b)
  rw [ratio, trace_gram, h, along_ball]

theorem ratio_differentiableAt (v : Fin 3 → ℝ) (x : Boson 2) : DifferentiableAt ℝ (ratio v) (gram x) := by
  have hp : (1 : ℝ) + ∑ b : Fin 3, gram x b b ≠ 0 := by rw [trace_gram]; positivity
  have hc : ∀ b c : ColorIndex 2, DifferentiableAt ℝ (fun G : ColorIndex 2 → ColorIndex 2 → ℝ => G b c) (gram x) := fun b c =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ColorIndex 2 => ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ColorIndex 2 => ColorIndex 2 → ℝ) b)).differentiableAt
  have h1 : DifferentiableAt ℝ (fun G : ColorIndex 2 → ColorIndex 2 → ℝ => ∑ b : Fin 3, ∑ c : Fin 3, v b * v c * G b c) (gram x) :=
    DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun c _ => (hc b c).const_mul _
  have h2 : DifferentiableAt ℝ (fun G : ColorIndex 2 → ColorIndex 2 → ℝ => 1 + ∑ b : Fin 3, G b b) (gram x) :=
    (DifferentiableAt.fun_sum fun b _ => hc b b).const_add _
  have key : ∀ p q : (ColorIndex 2 → ColorIndex 2 → ℝ) → ℝ, DifferentiableAt ℝ p (gram x) → DifferentiableAt ℝ q (gram x) → q (gram x) ≠ 0 →
      DifferentiableAt ℝ (fun G => p G / q G) (gram x) := fun p q a b c => by
    simp only [div_eq_mul_inv]; exact a.mul (b.inv c)
  exact key _ _ h1 h2 hp

/-- **The cut-offs commute with rotations of the axes.** -/
theorem cell_angular (i : Option (Fin m)) : Angular (cell β γ n i) := by
  have e : cell β γ n i = fun x => (fun G => weight β γ i fun j => ratio (n j) G) (gram x) := funext fun x => by
    simp only [ratio_gram]; rfl
  rw [e]
  refine angular_gram (N := 2) (φ := fun G => weight β γ i fun j => ratio (n j) G) fun x => ?_
  have h1 : DifferentiableAt ℝ (fun G : ColorIndex 2 → ColorIndex 2 → ℝ => fun j => ratio (n j) G) (gram x) :=
    differentiableAt_pi.mpr fun j => ratio_differentiableAt (n j) x
  exact (((weight_contDiff β γ i).differentiable (by simp)) _).comp (gram x) h1
end Cells

/-- **The partition.** -/
theorem exists_partition {η : ℝ} (hη : 0 < η) : ∃ (m : ℕ) (R : Fin m → Matrix (Fin 3) (Fin 3) ℝ) (χ : Option (Fin m) → Boson 2 → ℝ) (C ρ e₀ : ℝ),
    (∀ j, R j * (R j).transpose = 1 ∧ (R j).det = 1) ∧ (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ i)) ∧ (∀ i, Angular (χ i)) ∧
    (∀ x, ∑ i, χ i x ^ 2 = 1) ∧ 0 ≤ C ∧ (∀ i x, ‖cutoffGradient (χ i) x‖ ≤ C) ∧
    (∀ j x, χ (some j) x ≠ 0 → ‖x - valley 1 (along (R j 0) x) (R j 0)‖ ≤ η * ‖along (R j 0) x‖) ∧
    0 < ρ ∧ 0 < e₀ ∧ ∀ x, χ none x ≠ 0 → ρ ≤ ‖x‖ → e₀ * ‖x‖ ^ 4 ≤ V x := by
  -- `β < γ < κ² < 1`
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
  choose R hR1 hR2 hR3 using fun j => exists_rotation (e j) (he j)
  have hal : ∀ j x, ‖along (R j 0) x‖ = ‖along (e j) x‖ := fun j x => by
    rcases hR3 j with h | h
    · rw [h]
    · rw [h]; exact along_neg _ _
  have hun : ∀ j, ∑ b, R j 0 b ^ 2 = 1 := fun j => by
    have h := congrFun (congrFun (hR1 j) 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [← h]; exact Finset.sum_congr rfl fun b _ => sq _
  choose C hC0 hC using fun i => gradient_bounded (model_contDiff β γ (fun j => R j 0) i)
  -- radius of the outer region
  have hg : 0 < (1 - γ) / 2 := by linarith
  refine ⟨m, R, cell β γ fun j => R j 0, ∑ i, C i, √(2 / (1 - γ)), (1 - (κ + (1 - κ) / 2) ^ 2) / 2, fun j => ⟨hR1 j, hR2 j⟩, cell_contDiff β γ _,
    cell_angular β γ _, cell_sum β γ _, Finset.sum_nonneg fun i _ => hC0 i,
    fun i x => (hC i x).trans (Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ i)), fun j x hx => ?_, ?_, ?_, fun x hx hρ => ?_⟩
  · refine cone_of_ge _ (hun j) hη.le x ?_
    have h1 : β < ‖along (R j 0) (univUnitBall x)‖ ^ 2 := weight_some hβγ hx
    have hp : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    rw [along_ball, lt_div_iff₀ hp, hβ, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hη2] at h1
    linarith
  · exact Real.sqrt_pos.mpr (div_pos two_pos (by linarith))
  · have : κ + (1 - κ) / 2 < 1 := by linarith
    have h0 : 0 ≤ κ + (1 - κ) / 2 := by linarith
    nlinarith
  · refine V_ge_net e hκ0 (by linarith) hnet x fun j => ?_
    have h1 : ‖along (R j 0) (univUnitBall x)‖ ^ 2 < γ := weight_none hβγ hx j
    have hp : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    rw [along_ball, div_lt_iff₀ hp, hal] at h1
    have h2 : 2 / (1 - γ) ≤ ‖x‖ ^ 2 := by
      have := (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).mpr hρ
      rwa [Real.sq_sqrt (div_nonneg zero_le_two (by linarith))] at this
    rw [div_le_iff₀ (by linarith)] at h2
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hκ2]
    nlinarith

#print axioms gradient_bounded
#print axioms cell_angular
#print axioms exists_partition
end
end FCP.ColourPartition
