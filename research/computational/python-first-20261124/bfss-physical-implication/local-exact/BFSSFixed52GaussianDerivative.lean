import diagnostics.Fixed52ExchangeChunks.DomainAdapter
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52GaussianDerivative
noncomputable section

open OAI.BFSSQuantum FCP.BFSSFixed52 MeasureTheory Metric Filter Set
open scoped BigOperators Topology

open private projectionSq in profileQuadratic

abbrev D := Boson 2 →L[ℝ] ℝ

private def coord (i : SpaceIndex) (a : TrialColor) : D :=
  EuclideanSpace.proj (𝕜 := ℝ) (i, a)

private def direction (n : ProfileSphere) (i : SpaceIndex) : D :=
  ∑ a : TrialColor, (n : ProfileAxis) a • coord i a

private theorem direction_apply (n : ProfileSphere) (i : SpaceIndex) (X : Boson 2) :
    direction n i X = ∑ a : TrialColor, (n : ProfileAxis) a * X (i, a) := by
  simp only [direction, sum_apply, smul_apply,
    smul_eq_mul] <;> rfl

private def squareD (L : D) (X : Boson 2) : D :=
  (2 * L X) • L

private theorem square_hasFDerivAt (L : D) (X : Boson 2) :
    HasFDerivAt (fun Y => (L Y)^2) (squareD L X) X := by
  simpa [squareD, two_nsmul, two_mul] using (L.hasFDerivAt (x := X)).pow 2

def quadraticD (w : ℚ × ℚ) (X : Boson 2) (n : ProfileSphere) : D :=
  (w.1 : ℝ) • (∑ i : SpaceIndex, ∑ a : TrialColor, squareD (coord i a) X) -
    ((w.1 : ℝ) - (w.2 : ℝ)) • (∑ i : SpaceIndex, squareD (direction n i) X)

theorem quadratic_hasFDerivAt (w : ℚ × ℚ) (X : Boson 2) (n : ProfileSphere) :
    HasFDerivAt (fun Y => profileQuadratic w n (trialCoordinates Y)) (quadraticD w X n) X := by
  have hS : HasFDerivAt (fun Y : Boson 2 => ∑ i : SpaceIndex, ∑ a : TrialColor, (coord i a Y)^2)
      (∑ i : SpaceIndex, ∑ a : TrialColor, squareD (coord i a) X) X :=
    HasFDerivAt.fun_sum (fun i _ => HasFDerivAt.fun_sum (fun a _ => square_hasFDerivAt (coord i a) X))
  have hP : HasFDerivAt (fun Y : Boson 2 => ∑ i : SpaceIndex, (direction n i Y)^2)
      (∑ i : SpaceIndex, squareD (direction n i) X) X :=
    HasFDerivAt.fun_sum (fun i _ => square_hasFDerivAt (direction n i) X)
  have h := (hS.const_smul (w.1 : ℝ)).sub (hP.const_smul ((w.1 : ℝ) - (w.2 : ℝ)))
  have he : ((w.1 : ℝ) • (fun Y : Boson 2 => ∑ i : SpaceIndex, ∑ a : TrialColor, (coord i a Y)^2) -
      ((w.1 : ℝ) - (w.2 : ℝ)) • (fun Y : Boson 2 => ∑ i : SpaceIndex, (direction n i Y)^2)) =
      (fun Y : Boson 2 => profileQuadratic w n (trialCoordinates Y)) := by
    funext Y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, profileQuadratic,
      invariantS, projectionSq, direction_apply]
    <;> rfl
  rw [he] at h
  exact h

theorem quadraticD_continuous (w : ℚ × ℚ) :
    Continuous (fun z : Boson 2 × ProfileSphere => quadraticD w z.1 z.2) := by
  unfold quadraticD squareD direction
  fun_prop

private theorem squareD_smul (L : D) (t : ℝ) (X : Boson 2) :
    squareD L (t • X) = t • squareD L X := by
  simp only [squareD, map_smul, smul_eq_mul, smul_smul]
  congr 1
  ring

theorem quadraticD_smul (w : ℚ × ℚ) (t : ℝ) (X : Boson 2) (n : ProfileSphere) :
    quadraticD w (t • X) n = t • quadraticD w X n := by
  simp only [quadraticD, squareD_smul, ← Finset.smul_sum, smul_sub, smul_smul,
    mul_comm (w.1 : ℝ) t, mul_comm ((w.1 : ℝ) - (w.2 : ℝ)) t]

private theorem norm_smul_D (t : ℝ) (L : D) : ‖t • L‖ = |t| * ‖L‖ := by
  rw [norm_smul, Real.norm_eq_abs]

theorem quadraticD_linear_bound (w : ℚ × ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Boson 2, ∀ n : ProfileSphere,
      ‖quadraticD w X n‖ ≤ C * (1 + ‖X‖) := by
  have hk : IsCompact (closedBall (0 : Boson 2) 1 ×ˢ (univ : Set ProfileSphere)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨B, hB⟩ := hk.bddAbove_image (quadraticD_continuous w).norm.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun X n => ?_⟩
  let t := 1 + ‖X‖
  have ht : 0 < t := by dsimp only [t]; positivity
  let Y := t⁻¹ • X
  have hY : Y ∈ closedBall (0 : Boson 2) 1 := by
    change t⁻¹ • X ∈ closedBall (0 : Boson 2) 1
    rw [mem_closedBall, dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr ht.le)]
    apply (inv_mul_le_iff₀ ht).mpr
    dsimp only [t]
    linarith
  have hXY : t • Y = X := by
    dsimp only [Y]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hYn : (Y,n) ∈ closedBall (0 : Boson 2) 1 ×ˢ (univ : Set ProfileSphere) :=
    ⟨hY, mem_univ n⟩
  have hb : ‖quadraticD w Y n‖ ≤ max B 0 :=
    (hB (mem_image_of_mem _ hYn)).trans (le_max_left _ _)
  calc
    ‖quadraticD w X n‖ = t * ‖quadraticD w Y n‖ := by
      calc
        ‖quadraticD w X n‖ = ‖quadraticD w (t • Y) n‖ :=
          congrArg (fun Z : Boson 2 => ‖quadraticD w Z n‖) hXY.symm
        _ = ‖t • quadraticD w Y n‖ := congrArg norm (quadraticD_smul w t Y n)
        _ = _ := by rw [norm_smul_D, abs_of_nonneg ht.le]
    _ ≤ t * max B 0 := mul_le_mul_of_nonneg_left hb ht.le
    _ = max B 0 * (1 + ‖X‖) := mul_comm _ _

def gaussianIntegrand (w : ℚ × ℚ) (X : Boson 2) (n : ProfileSphere) : ℝ :=
  Real.exp (-profileQuadratic w n (trialCoordinates X) / 2)

def gaussianIntegrandD (w : ℚ × ℚ) (X : Boson 2) (n : ProfileSphere) : D :=
  gaussianIntegrand w X n • ((-(1 / 2 : ℝ)) • quadraticD w X n)

theorem gaussianIntegrand_hasFDerivAt (w : ℚ × ℚ) (X : Boson 2) (n : ProfileSphere) :
    HasFDerivAt (fun Y => gaussianIntegrand w Y n) (gaussianIntegrandD w X n) X := by
  have h := ((quadratic_hasFDerivAt w X n).const_smul (-(1 / 2 : ℝ))).exp
  have he (Y : Boson 2) :
      -(1 / 2 : ℝ) • profileQuadratic w n (trialCoordinates Y) =
        -profileQuadratic w n (trialCoordinates Y) / 2 := by
    rw [smul_eq_mul]
    ring
  simpa only [Pi.smul_apply, he, gaussianIntegrand, gaussianIntegrandD] using h

private theorem gaussianIntegrand_continuous (w : ℚ × ℚ) :
    Continuous (fun z : Boson 2 × ProfileSphere => gaussianIntegrand w z.1 z.2) := by
  unfold gaussianIntegrand profileQuadratic projectionSq invariantS trialCoordinates
  fun_prop

theorem gaussianIntegrandD_continuous (w : ℚ × ℚ) :
    Continuous (fun z : Boson 2 × ProfileSphere => gaussianIntegrandD w z.1 z.2) := by
  have hh : Continuous (fun z : Boson 2 × ProfileSphere => (-(1 / 2 : ℝ)) • quadraticD w z.1 z.2) :=
    (quadraticD_continuous w).const_smul (-(1 / 2 : ℝ))
  exact (gaussianIntegrand_continuous w).smul hh

private theorem width_lower (j : Fin 2) : (widths j).2 = 29 / 20 ∧ (widths j).2 ≤ (widths j).1 := by
  fin_cases j <;> norm_num [widths]

private theorem gaussianIntegrand_le (j : Fin 2) (X : Boson 2) (n : ProfileSphere) :
    gaussianIntegrand (widths j) X n ≤ Real.exp (-(29 / 40 : ℝ) * ‖X‖ ^ 2) := by
  unfold gaussianIntegrand
  apply Real.exp_le_exp.mpr
  have hs : invariantS (trialCoordinates X) = ‖X‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [invariantS, trialCoordinates, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
    rfl
  have h := (profileQuadratic_bounds _ (width_lower j).2 n (trialCoordinates X)).1
  rw [(width_lower j).1, hs] at h
  push_cast at h
  linarith only [h]

theorem gaussianIntegrandD_bound (j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Boson 2, ∀ n : ProfileSphere,
      ‖gaussianIntegrandD (widths j) X n‖ ≤
        C * (1 + ‖X‖) * Real.exp (-(29 / 40 : ℝ) * ‖X‖ ^ 2) := by
  obtain ⟨B, hB, hb⟩ := quadraticD_linear_bound (widths j)
  refine ⟨B / 2, by positivity, fun X n => ?_⟩
  unfold gaussianIntegrandD
  have hg : 0 ≤ gaussianIntegrand (widths j) X n := (Real.exp_pos _).le
  rw [norm_smul_D, abs_of_nonneg hg, norm_smul_D,
    abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ Real.exp (-(29 / 40 : ℝ) * ‖X‖ ^ 2) * (1 / 2 * (B * (1 + ‖X‖))) :=
      mul_le_mul (gaussianIntegrand_le j X n)
        (mul_le_mul_of_nonneg_left (hb X n) (by norm_num))
        (by positivity) (Real.exp_pos _).le
    _ = _ := by ring

def averagedD (j : Fin 2) (X : Boson 2) : D :=
  ∫ n : ProfileSphere, gaussianIntegrandD (widths j) X n ∂profileSphereMeasure

/-- Compact parameter differentiation, with the ambient space kept abstract. -/
private theorem compact_average_hasFDerivAt {H S : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    (F : H → S → ℝ) (F' : H → S → H →L[ℝ] ℝ)
    (hF : Continuous (fun z : H × S => F z.1 z.2))
    (hD : Continuous (fun z : H × S => F' z.1 z.2))
    (hdiff : ∀ x n, HasFDerivAt (fun y => F y n) (F' x n) x) (x : H) :
    HasFDerivAt (fun y => ∫ n, F y n ∂μ) (∫ n, F' x n ∂μ) x := by
  have hk : IsCompact (closedBall x 1 ×ˢ (univ : Set S)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨C, hC⟩ := hk.bddAbove_image hD.norm.continuousOn
  have hcont (y : H) : Continuous (F y) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hdcont : Continuous (F' x) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hb : ∀ᵐ n ∂μ, ∀ y ∈ ball x 1, ‖F' y n‖ ≤ C :=
    Eventually.of_forall fun n y hy =>
      hC (mem_image_of_mem _ (show (y,n) ∈ closedBall x 1 ×ˢ (univ : Set S) from
        ⟨ball_subset_closedBall hy, mem_univ n⟩))
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun y => (hcont y).aestronglyMeasurable
  have hint : Integrable (F x) μ :=
    (hcont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff' : ∀ᵐ n ∂μ, ∀ y ∈ ball x 1, HasFDerivAt (fun z => F z n) (F' y n) y :=
    Eventually.of_forall fun n y _ => hdiff y n
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := F) (F' := F') (bound := fun _ => C)
    (ball_mem_nhds x (by norm_num)) hmeas hint hdcont.aestronglyMeasurable hb
    (integrable_const C) hdiff'

theorem gaussianProfile_hasFDerivAt (j : Fin 2) (X : Boson 2) :
    HasFDerivAt (gaussianProfile (widths j)) (averagedD j X) X := by
  change HasFDerivAt (fun Y : Boson 2 => ∫ n : ProfileSphere,
      gaussianIntegrand (widths j) Y n ∂profileSphereMeasure)
    (∫ n : ProfileSphere, gaussianIntegrandD (widths j) X n ∂profileSphereMeasure) X
  exact compact_average_hasFDerivAt profileSphereMeasure
    (gaussianIntegrand (widths j)) (gaussianIntegrandD (widths j))
    (gaussianIntegrand_continuous (widths j)) (gaussianIntegrandD_continuous (widths j))
    (gaussianIntegrand_hasFDerivAt (widths j)) X

theorem averagedD_continuous (j : Fin 2) : Continuous (averagedD j) := by
  unfold averagedD
  simpa only [Measure.restrict_univ, Function.uncurry] using
    (continuous_parametric_integral_of_continuous (μ := profileSphereMeasure)
      (gaussianIntegrandD_continuous (widths j)) isCompact_univ)

theorem gaussianProfile_contDiff_one (j : Fin 2) : ContDiff ℝ 1 (gaussianProfile (widths j)) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨averagedD j, averagedD_continuous j, gaussianProfile_hasFDerivAt j⟩

theorem gaussianProfile_fderiv_bound (j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Boson 2,
      ‖fderiv ℝ (gaussianProfile (widths j)) X‖ ≤
        C * (1 + ‖X‖) * Real.exp (-(29 / 40 : ℝ) * ‖X‖ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := gaussianIntegrandD_bound j
  refine ⟨C, hC, fun X => ?_⟩
  rw [(gaussianProfile_hasFDerivAt j X).fderiv]
  unfold averagedD
  have h := norm_integral_le_of_norm_le_const (μ := profileSphereMeasure)
    (ae_of_all _ (hb X))
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using h

#print axioms quadratic_hasFDerivAt
#print axioms quadraticD_continuous
#print axioms quadraticD_smul
#print axioms quadraticD_linear_bound
#print axioms gaussianIntegrand_hasFDerivAt
#print axioms gaussianIntegrandD_continuous
#print axioms gaussianIntegrandD_bound
#print axioms gaussianProfile_hasFDerivAt
#print axioms averagedD_continuous
#print axioms gaussianProfile_contDiff_one
#print axioms gaussianProfile_fderiv_bound

end
end FCP.BFSSFixed52GaussianDerivative
