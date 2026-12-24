import MultiplierSize
import CutoffIdentity
import OAI.MathematicalPhysics.BFSS.Cutoffs

/-! LOCAL CANDIDATE, not qualified. The cut-off estimate for the rotation generator on the original smooth core, for every
`N`, every algebra datum and every pair `i ≠ j`. Constants are those of the RWE review. Core functions only: nothing here
about closed operators, zero modes, invariance or spectrum. -/
set_option autoImplicit false

namespace FCP.CoreEstimate
noncomputable section
open Matrix MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData OAI.BFSSGamma
open FCP.CoreRotation (rotationMultiplier rotation_eq_charge_anticommutators rotation_charge_commutator rotation_multiplier_commutator)
open FCP.MultiplierSize

variable {N : ℕ}
local notation "Smooth" χ => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ

/-- The fermionic part `θ γ^iγ^j θ`. -/
def fiberQuadratic (M : AlgebraData N) (i j : SpaceIndex) : Fermion N →L[ℂ] Fermion N :=
  ∑ β, ∑ β', ∑ a, (((M.gamma i * M.gamma j) β β' : ℝ) : ℂ) • (M.theta β a * M.theta β' a)

theorem rotation_apply (M : AlgebraData N) (i j : SpaceIndex) (f : SmoothCore N) (x : Boson N) :
    FCP.CoreRotation.rotation M i j f x = (-Complex.I) • ∑ a, ((x (i, a) : ℂ) • coordinateDerivative j a f x -
      (x (j, a) : ℂ) • coordinateDerivative i a f x) - (Complex.I / 4) • fiberQuadratic M i j (f x) := by
  have h : FCP.CoreRotation.rotation M i j f x = (∑ a, ((x (i, a) : ℂ) • ((-Complex.I) • coordinateDerivative j a f x) -
      (x (j, a) : ℂ) • ((-Complex.I) • coordinateDerivative i a f x))) -
      (Complex.I / 4) • ∑ β, ∑ β', ∑ a, (((M.gamma i * M.gamma j) β β' : ℝ) : ℂ) • M.theta β a (M.theta β' a (f x)) := by
    simp only [FCP.CoreRotation.rotation, FCP.RotationAlgebra.J, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, IsSubApply.sub_apply,
      IsSMulApply.smul_apply, _root_.sum_apply]
    rfl
  rw [h]
  congr 1
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_sub, smul_comm (-Complex.I), smul_comm (-Complex.I)]
  · simp only [fiberQuadratic, _root_.sum_apply, IsSMulApply.smul_apply]
    rfl

-- Opaque from here on: unfolding them on the smooth core is what exhausts the elaborator.
attribute [local irreducible] FCP.CoreRotation.rotation rotationMultiplier

/-- The gradient points along `x`. -/
def Radial (χ : Boson N → ℝ) : Prop := ∃ c : Boson N → ℝ, ∀ x, cutoffGradient χ x = c x • x

theorem coordinateDerivative_realCutoff (χ : Boson N → ℝ) (hχ : Smooth χ) (k : SpaceIndex) (a : ColorIndex N)
    (f : SmoothCore N) (x : Boson N) : coordinateDerivative k a (realCutoff χ hχ f) x =
      (χ x : ℂ) • coordinateDerivative k a f x + (cutoffGradient χ x (k, a) : ℂ) • f x := by
  have h := coordinateDerivative_multiplier k a (fun y => (χ y : ℂ)) (Complex.ofRealCLM.contDiff.comp hχ) f x
  rw [realCutoff_derivative χ hχ] at h
  exact h

theorem rotation_realCutoff (M : AlgebraData N) (i j : SpaceIndex) (χ : Boson N → ℝ) (hχ : Smooth χ) (hr : Radial χ)
    (f : SmoothCore N) : FCP.CoreRotation.rotation M i j (realCutoff χ hχ f) = realCutoff χ hχ (FCP.CoreRotation.rotation M i j f) := by
  obtain ⟨c, hc⟩ := hr
  apply DFunLike.ext
  intro x
  change _ = (χ x : ℂ) • FCP.CoreRotation.rotation M i j f x
  rw [rotation_apply, rotation_apply]
  have e : ∀ a, (x (i, a) : ℂ) • coordinateDerivative j a (realCutoff χ hχ f) x -
      (x (j, a) : ℂ) • coordinateDerivative i a (realCutoff χ hχ f) x =
      (χ x : ℂ) • ((x (i, a) : ℂ) • coordinateDerivative j a f x - (x (j, a) : ℂ) • coordinateDerivative i a f x) := fun a => by
    rw [coordinateDerivative_realCutoff, coordinateDerivative_realCutoff, hc x]
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    module
  have e2 : fiberQuadratic M i j (realCutoff χ hχ f x) = (χ x : ℂ) • fiberQuadratic M i j (f x) :=
    map_smul (fiberQuadratic M i j) (χ x : ℂ) (f x)
  simp only [e, e2, ← Finset.smul_sum]
  module

theorem multiplier_realCutoff (M : AlgebraData N) (i j : SpaceIndex) (α : SpinIndex) (χ : Boson N → ℝ) (hχ : Smooth χ)
    (f : SmoothCore N) :
    rotationMultiplier M i j α (realCutoff χ hχ f) = realCutoff χ hχ (rotationMultiplier M i j α f) := by
  apply DFunLike.ext
  intro x
  change _ = (χ x : ℂ) • rotationMultiplier M i j α f x
  rw [rotationMultiplier_apply, rotationMultiplier_apply]
  exact map_smul (M.cliffordLinear (coefficient M i j α x)) (χ x : ℂ) (f x)

theorem realCutoff_symmetric (χ : Boson N → ℝ) (hχ : Smooth χ) : CoreSymmetric (realCutoff χ hχ) := fun f g => by
  rw [coreToL2_inner, coreToL2_inner]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change inner ℂ ((χ x : ℂ) • f x) (g x) = inner ℂ (f x) ((χ x : ℂ) • g x)
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-! ### Two integral bounds. -/

theorem coreHolder (G g : SmoothCore N) : ∫ x, ‖G x‖ * ‖g x‖ ≤ ‖coreToL2 G‖ * ‖coreToL2 g‖ := by
  have mem : ∀ f : SmoothCore N, MemLp f (ENNReal.ofReal 2) (volume : Measure (Boson N)) := fun f =>
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure (Boson N))) Real.HolderConjugate.two_two (mem G) (mem g)
  have e : ∀ f : SmoothCore N, (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖coreToL2 f‖ := fun f => by
    simp only [Real.rpow_two]
    rw [← coreToL2_norm_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rwa [e, e] at h

theorem coreNorm_mono {f g : SmoothCore N} (C : ℝ) (hC : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C * ‖g x‖) :
    ‖coreToL2 f‖ ≤ C * ‖coreToL2 g‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  rw [mul_pow, coreToL2_norm_sq, coreToL2_norm_sq, ← integral_const_mul]
  refine integral_mono (coreNormSq_integrable f) ((coreNormSq_integrable g).const_mul _) fun x => ?_
  change ‖f x‖ ^ 2 ≤ C ^ 2 * ‖g x‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2

/-- `Σ_α ‖Λ_α χ g‖² ≤ (ρ²/32) ‖g‖²` when `0 ≤ χ ≤ 1` vanishes for `|x| > ρ`. -/
theorem multiplier_L2_bound (M : AlgebraData N) (i j : SpaceIndex) (χ : Boson N → ℝ) (hχ : Smooth χ) (ρ : ℝ)
    (h1 : ∀ x, |χ x| ≤ 1) (hρ : ∀ x, χ x ≠ 0 → ‖x‖ ≤ ρ) (g : SmoothCore N) :
    ∑ α, ‖coreToL2 (rotationMultiplier M i j α (realCutoff χ hχ g))‖ ^ 2 ≤ ρ ^ 2 / 32 * ‖coreToL2 g‖ ^ 2 := by
  simp only [coreToL2_norm_sq]
  rw [← integral_finsetSum _ fun α _ => coreNormSq_integrable _, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun α _ => coreNormSq_integrable _)
    ((coreNormSq_integrable g).const_mul _) fun x => ?_
  refine (rotationMultiplier_bound M i j (realCutoff χ hχ g) x).trans ?_
  change ‖x‖ ^ 2 / 32 * ‖(χ x : ℂ) • g x‖ ^ 2 ≤ ρ ^ 2 / 32 * ‖g x‖ ^ 2
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  by_cases h0 : χ x = 0
  · rw [h0, abs_zero]
    have : 0 ≤ ρ ^ 2 / 32 * ‖g x‖ ^ 2 := by positivity
    simpa using this
  · have a1 : ‖x‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hρ x h0) 2
    have a2 : |χ x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (h1 x)
    calc ‖x‖ ^ 2 / 32 * (|χ x| ^ 2 * ‖g x‖ ^ 2) ≤ ρ ^ 2 / 32 * (1 * ‖g x‖ ^ 2) := by gcongr
      _ = _ := by rw [one_mul]

/-- `[Q_α, χ²] h = 2 (-i) S_α(∇χ) (χ h)`. -/
theorem commutator_apply (M : AlgebraData N) (α : SpinIndex) (χ : Boson N → ℝ) (hχ : Smooth χ) (h : SmoothCore N)
    (x : Boson N) : (M.charge α (realCutoff χ hχ (realCutoff χ hχ h)) -
        realCutoff χ hχ (realCutoff χ hχ (M.charge α h))) x =
      (2 : ℂ) • ((-Complex.I) • M.principalSymbol (Pi.single α 1) (cutoffGradient χ x) (realCutoff χ hχ h x)) := by
  change M.charge α (realCutoff χ hχ (realCutoff χ hχ h)) x - (χ x : ℂ) • ((χ x : ℂ) • M.charge α h x) = _
  rw [M.charge_realCutoff, M.charge_realCutoff]
  have e : realCutoff χ hχ h x = (χ x : ℂ) • h x := rfl
  rw [e, map_smul]
  module

/-- The commutator term. `G` is any core function that dominates `|x| |∇χ| |f|`. -/
theorem commutator_term_bound (M : AlgebraData N) (i j : SpaceIndex) (χ : Boson N → ℝ) (hχ : Smooth χ)
    (f h G : SmoothCore N) (hG : ∀ x, ‖x‖ * ‖cutoffGradient χ x‖ * ‖f x‖ ≤ ‖G x‖) :
    ‖∑ α, inner ℂ (coreToL2 (M.charge α (realCutoff χ hχ (realCutoff χ hχ h)) -
        realCutoff χ hχ (realCutoff χ hχ (M.charge α h)))) (coreToL2 (rotationMultiplier M i j α f))‖ ≤
      ‖coreToL2 G‖ * ‖coreToL2 (realCutoff χ hχ h)‖ := by
  let P : SpinIndex → SmoothCore N := fun α => M.charge α (realCutoff χ hχ (realCutoff χ hχ h)) -
    realCutoff χ hχ (realCutoff χ hχ (M.charge α h))
  let g := realCutoff χ hχ h
  have hP : ∀ α x, ‖P α x‖ ^ 2 = 2 * (‖cutoffGradient χ x‖ * ‖g x‖) ^ 2 := fun α x => by
    simp only [P, commutator_apply]
    rw [norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, mul_pow,
      M.principalSymbol_unit_norm_sq _ (basisSpinor_unit α), Complex.norm_ofNat]
    ring
  change ‖∑ α, inner ℂ (coreToL2 (P α)) (coreToL2 (rotationMultiplier M i j α f))‖ ≤ ‖coreToL2 G‖ * ‖coreToL2 g‖
  simp only [coreToL2_inner]
  rw [← integral_finsetSum _ fun α _ => coreInner_integrable _ _]
  have hint : Integrable (fun x => ‖G x‖ * ‖g x‖) (volume : Measure (Boson N)) :=
    (G.continuous.norm.mul g.continuous.norm).integrable_of_hasCompactSupport (g.hasCompactSupport.norm.mul_left)
  refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun x => ?_)).trans (coreHolder G g)
  calc ‖∑ α, inner ℂ (P α x) (rotationMultiplier M i j α f x)‖
      ≤ ∑ α, ‖P α x‖ * ‖rotationMultiplier M i j α f x‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => norm_inner_le_norm _ _)
    _ ≤ (‖x‖ * ‖cutoffGradient χ x‖ * ‖f x‖) * ‖g x‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
        have b1 : ∑ α, ‖P α x‖ ^ 2 = 32 * (‖cutoffGradient χ x‖ * ‖g x‖) ^ 2 := by
          simp only [hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
        rw [b1]
        calc _ ≤ 32 * (‖cutoffGradient χ x‖ * ‖g x‖) ^ 2 * (‖x‖ ^ 2 / 32 * ‖f x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (rotationMultiplier_bound M i j f x) (by positivity)
          _ = _ := by ring
    _ ≤ ‖G x‖ * ‖g x‖ := mul_le_mul_of_nonneg_right (hG x) (norm_nonneg _)

theorem gamma_antisymm (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (α β : SpinIndex) :
    (M.gamma i * M.gamma j) β α = -(M.gamma i * M.gamma j) α β := by
  have h : (M.gamma i * M.gamma j)ᵀ = -(M.gamma i * M.gamma j) := by
    rw [transpose_mul, (M.gamma_symmetric i).eq, (M.gamma_symmetric j).eq]
    exact gamma_anti M.gamma M.gamma_clifford hij.symm
  exact congrArg (fun A : Mat => A α β) h

/-- The estimate at an abstract carrier: `cutoff_identity` and Cauchy-Schwarz. -/
theorem abstract_estimate {D E S : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype S] (e : D →ₗ[ℂ] E) (J c : D →ₗ[ℂ] D) (Q L : S → D →ₗ[ℂ] D) (B : S → S → ℝ) (hB : ∀ α β, B β α = -B α β)
    (sJ : ∀ f g, inner ℂ (e (J f)) (e g) = inner ℂ (e f) (e (J g)))
    (sc : ∀ f g, inner ℂ (e (c f)) (e g) = inner ℂ (e f) (e (c g)))
    (sQ : ∀ α f g, inner ℂ (e (Q α f)) (e g) = inner ℂ (e f) (e (Q α g)))
    (sL : ∀ α f g, inner ℂ (e (L α f)) (e g) = inner ℂ (e f) (e (L α g)))
    (cJ : ∀ f, J (c f) = c (J f)) (cL : ∀ α f, L α (c f) = c (L α f))
    (hJ : ∀ f, J f = ∑ α, (Q α (L α f) + L α (Q α f)))
    (hQ : ∀ α f, J (Q α f) - Q α (J f) = (Complex.I / 2) • ∑ β, (B α β : ℂ) • Q β f)
    (hL : ∀ α f, J (L α f) - L α (J f) = (Complex.I / 2) • ∑ β, (B α β : ℂ) • L β f)
    (f : D) (A ρ q : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hq : 0 ≤ q)
    (b1 : ‖∑ α, inner ℂ (e (Q α (c (c (J f))) - c (c (Q α (J f))))) (e (L α f))‖ ≤ A * ‖e (c (J f))‖)
    (b2 : ∑ α, ‖e (L α (c (c (J f))))‖ ^ 2 ≤ ρ ^ 2 / 32 * ‖e (c (J f))‖ ^ 2)
    (b3 : ∑ α, ‖e (Q α f)‖ ^ 2 = 16 * q) : ‖e (c (J f))‖ ≤ A + Real.sqrt 2 * ρ * Real.sqrt q := by
  have id1 := FCP.CutoffIdentity.cutoff_identity e J (c.comp c) Q L B hB sJ
    (fun f g => (sc (c f) g).trans (sc f (c g))) sQ sL
    (fun f => by simp only [LinearMap.comp_apply, cJ]) (fun α f => by simp only [LinearMap.comp_apply, cL]) hJ hQ hL f
  simp only [LinearMap.comp_apply] at id1
  generalize J f = h at *
  have e0 : ‖inner ℂ (e (c (c h))) (e h)‖ = ‖e (c h)‖ ^ 2 := by
    rw [sc, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have b4 : ‖∑ α, (inner ℂ (e (Q α f)) (e (L α (c (c h)))) + inner ℂ (e (L α (c (c h)))) (e (Q α f)))‖ ≤
      Real.sqrt 2 * ρ * Real.sqrt q * ‖e (c h)‖ := by
    calc _ ≤ ∑ α, 2 * (‖e (Q α f)‖ * ‖e (L α (c (c h)))‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => (norm_add_le _ _).trans ?_)
          have k1 := norm_inner_le_norm (𝕜 := ℂ) (e (Q α f)) (e (L α (c (c h))))
          have k2 := norm_inner_le_norm (𝕜 := ℂ) (e (L α (c (c h)))) (e (Q α f))
          linarith
      _ = 2 * ∑ α, ‖e (Q α f)‖ * ‖e (L α (c (c h)))‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
          refine le_of_sq_le_sq ?_ (by positivity)
          have k := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun α => ‖e (Q α f)‖) fun α => ‖e (L α (c (c h)))‖
          rw [b3] at k
          have k2 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 16 * q)
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hq]
          calc _ ≤ 2 ^ 2 * (16 * q * (ρ ^ 2 / 32 * ‖e (c h)‖ ^ 2)) := mul_le_mul_of_nonneg_left (k.trans k2) (by norm_num)
            _ = _ := by ring
  have key : ‖e (c h)‖ ^ 2 ≤ (A + Real.sqrt 2 * ρ * Real.sqrt q) * ‖e (c h)‖ := by
    rw [← e0, add_mul]
    exact (congrArg norm id1).trans_le ((norm_add_le _ _).trans (add_le_add b1 b4))
  by_cases h0 : ‖e (c h)‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖e (c h)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_right (by rw [← sq]; exact key) hp

theorem charge_sum_sq (M : AlgebraData N) (f : SmoothCore N) :
    ∑ α, ‖coreToL2 (M.charge α f)‖ ^ 2 = 16 * M.coreForm f := by unfold coreForm; ring

private theorem charge_relation (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (α : SpinIndex) (f : SmoothCore N) :
    FCP.CoreRotation.rotation M i j (M.charge α f) - M.charge α (FCP.CoreRotation.rotation M i j f) =
      (Complex.I / 2) • ∑ β, (((M.gamma i * M.gamma j) α β : ℝ) : ℂ) • M.charge β f :=
  sub_eq_of_eq_add' (rotation_charge_commutator M hij α f)
private theorem multiplier_relation (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (α : SpinIndex) (f : SmoothCore N) :
    FCP.CoreRotation.rotation M i j (rotationMultiplier M i j α f) -
        rotationMultiplier M i j α (FCP.CoreRotation.rotation M i j f) =
      (Complex.I / 2) • ∑ β, (((M.gamma i * M.gamma j) α β : ℝ) : ℂ) • rotationMultiplier M i j β f :=
  sub_eq_of_eq_add' (rotation_multiplier_commutator M hij α f)

/-- **The estimate.** `χ` smooth and radial, `|χ| ≤ 1`, zero for `|x| > ρ`; `G` any core function with
`|x| |∇χ| |f| ≤ |G|`. Then `‖χ J_ij f‖ ≤ ‖G‖ + √2 ρ q(f)^{1/2}`. -/
theorem cutoff_estimate (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (χ : Boson N → ℝ) (hχ : Smooth χ)
    (hr : Radial χ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (h1 : ∀ x, |χ x| ≤ 1) (hρ : ∀ x, χ x ≠ 0 → ‖x‖ ≤ ρ)
    (f G : SmoothCore N) (hG : ∀ x, ‖x‖ * ‖cutoffGradient χ x‖ * ‖f x‖ ≤ ‖G x‖) :
    ‖coreToL2 (realCutoff χ hχ (FCP.CoreRotation.rotation M i j f))‖ ≤
      ‖coreToL2 G‖ + Real.sqrt 2 * ρ * Real.sqrt (M.coreForm f) := by
  have b1 := commutator_term_bound M i j χ hχ f (FCP.CoreRotation.rotation M i j f) G hG
  have b2 := multiplier_L2_bound M i j χ hχ ρ h1 hρ (realCutoff χ hχ (FCP.CoreRotation.rotation M i j f))
  have b3 := charge_sum_sq M f
  have a1 := rotation_symmetric M hij
  have a2 := realCutoff_symmetric χ hχ
  have a3 := fun α => M.charge_symmetric α
  have a4 := rotationMultiplier_symmetric M i j
  have a5 := rotation_realCutoff M i j χ hχ hr
  have a6 := fun α => multiplier_realCutoff M i j α χ hχ
  have a7 := rotation_eq_charge_anticommutators M hij
  have a8 := charge_relation M hij
  have a9 := multiplier_relation M hij
  have hq := M.coreForm_nonneg f
  have a0 := gamma_antisymm M hij
  unfold CoreSymmetric at a1 a2 a3 a4
  revert b1 b2 b3 a1 a2 a3 a4 a5 a6 a7 a8 a9 hq a0
  generalize FCP.CoreRotation.rotation M i j = J
  generalize realCutoff χ hχ = c
  generalize rotationMultiplier M i j = L
  generalize M.gamma i * M.gamma j = B
  generalize M.coreForm f = q
  generalize M.charge = Q
  generalize (coreToL2 : SmoothCore N →ₗ[ℂ] FullL2 N) = e
  intro b1 b2 b3 a1 a2 a3 a4 a5 a6 a7 a8 a9 hq a0
  exact abstract_estimate e J c Q L (fun α β => B α β) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 f ‖e G‖ ρ q (norm_nonneg _) hρ0 hq
    b1 b2 b3

#print axioms rotation_apply
#print axioms rotation_realCutoff
#print axioms cutoff_estimate
end
end FCP.CoreEstimate
