import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The literal normalized-sphere Gaussian profile and its bounds on the original coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum
open MeasureTheory Metric Filter Asymptotics
open scoped BigOperators Topology

abbrev ProfileAxis := EuclideanSpace ℝ TrialColor
abbrev ProfileSphere := sphere (0 : ProfileAxis) 1

private def sphereArea : Measure ProfileSphere :=
  (volume : Measure ProfileAxis).toSphere

instance : IsFiniteMeasure sphereArea := by
  unfold sphereArea
  infer_instance

/-- Divide the surface measure induced by Euclidean volume by its total mass. -/
def profileSphereMeasure : Measure ProfileSphere :=
  (sphereArea Set.univ)⁻¹ • sphereArea

instance : IsProbabilityMeasure profileSphereMeasure := by
  have h : sphereArea Set.univ ≠ 0 := by
    intro hzero
    have hnull : sphereArea = 0 := Measure.measure_univ_eq_zero.mp hzero
    exact Measure.toSphere_ne_zero (volume : Measure ProfileAxis) hnull
  constructor
  change (sphereArea Set.univ)⁻¹ * sphereArea Set.univ = 1
  exact ENNReal.inv_mul_cancel h (measure_ne_top sphereArea _)

private def projectionSq (n : ProfileSphere) (x : TrialCoordinates) : ℝ :=
  ∑ i : SpaceIndex, (∑ a : TrialColor, (n : ProfileAxis) a * x i a) ^ 2

/-- Evaluate tr((a I - (a - b) n nᵀ) X Xᵀ) with the literal pair (a,b). -/
def profileQuadratic (w : ℚ × ℚ) (n : ProfileSphere) (x : TrialCoordinates) : ℝ :=
  (w.1 : ℝ) * invariantS x - ((w.1 : ℝ) - (w.2 : ℝ)) * projectionSq n x

private theorem projectionSq_le (n : ProfileSphere) (x : TrialCoordinates) :
    projectionSq n x ≤ invariantS x := by
  have hn : ‖(n : ProfileAxis)‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hn2 : (∑ a : TrialColor, (n : ProfileAxis) a ^ 2) = 1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : TrialColor => ℝ) (n : ProfileAxis)
    rw [hn, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  unfold projectionSq invariantS
  apply Finset.sum_le_sum
  intro i _
  simpa only [hn2, one_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : TrialColor => (n : ProfileAxis) a) (x i)

private theorem projectionSq_nonneg (n : ProfileSphere) (x : TrialCoordinates) :
    0 ≤ projectionSq n x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem profileQuadratic_bounds (w : ℚ × ℚ) (hw : w.2 ≤ w.1)
    (n : ProfileSphere) (x : TrialCoordinates) :
    (w.2 : ℝ) * invariantS x ≤ profileQuadratic w n x ∧
      profileQuadratic w n x ≤ (w.1 : ℝ) * invariantS x := by
  have hw' : 0 ≤ (w.1 : ℝ) - (w.2 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hw)
  have h := mul_le_mul_of_nonneg_left (projectionSq_le n x) hw'
  have h0 := mul_nonneg hw' (projectionSq_nonneg n x)
  unfold profileQuadratic
  constructor <;> linarith only [h, h0]

#print axioms profileQuadratic_bounds

private theorem projectionSq_smul (n : ProfileSphere) (t : ℝ) (x : TrialCoordinates) :
    projectionSq n (t • x) = t ^ 2 * projectionSq n x := by
  unfold projectionSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : (∑ a : TrialColor, (n : ProfileAxis) a * (t • x) i a) =
      t * ∑ a : TrialColor, (n : ProfileAxis) a * x i a := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [h, mul_pow]

private theorem profileQuadratic_smul (w : ℚ × ℚ) (n : ProfileSphere) (t : ℝ) (x : TrialCoordinates) :
    profileQuadratic w n (t • x) = t ^ 2 * profileQuadratic w n x := by
  unfold profileQuadratic
  rw [invariantS_smul, projectionSq_smul]
  ring

/-- The literal Gaussian section profile averaged over normalized surface measure. -/
def gaussianProfile (w : ℚ × ℚ) (X : Boson 2) : ℝ :=
  ∫ n : ProfileSphere, Real.exp (-profileQuadratic w n (trialCoordinates X) / 2) ∂profileSphereMeasure

private theorem profileIntegrable (w : ℚ × ℚ) (X : Boson 2) :
    Integrable (fun n : ProfileSphere => Real.exp (-profileQuadratic w n (trialCoordinates X) / 2))
      profileSphereMeasure := by
  have h : Continuous (fun n : ProfileSphere =>
      Real.exp (-profileQuadratic w n (trialCoordinates X) / 2)) := by
    unfold profileQuadratic projectionSq
    fun_prop
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem gaussianProfile_zero (w : ℚ × ℚ) : gaussianProfile w 0 = 1 := by
  have hx : trialCoordinates (0 : Boson 2) = 0 := rfl
  simp [gaussianProfile, hx, profileQuadratic, invariantS, projectionSq, integral_const, measureReal_def]

#print axioms gaussianProfile_zero

private theorem widths_bounds (j : Fin 2) : (widths j).2 = 29 / 20 ∧ (widths j).2 ≤ (widths j).1 := by
  fin_cases j <;> norm_num [widths]

private theorem invariantS_nonneg (x : TrialCoordinates) : 0 ≤ invariantS x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gaussianProfile_le (j : Fin 2) (X : Boson 2) :
    gaussianProfile (widths j) X ≤ Real.exp (-(29 / 40 : ℝ) * invariantS (trialCoordinates X)) := by
  let C := Real.exp (-(29 / 40 : ℝ) * invariantS (trialCoordinates X))
  have hi (n : ProfileSphere) :
      Real.exp (-profileQuadratic (widths j) n (trialCoordinates X) / 2) ≤ C := by
    apply Real.exp_le_exp.mpr
    have hn := (profileQuadratic_bounds _ (widths_bounds j).2 n (trialCoordinates X)).1
    rw [(widths_bounds j).1] at hn
    push_cast at hn
    linarith only [hn]
  have h := integral_mono (profileIntegrable (widths j) X)
    (integrable_const C) hi
  simpa only [gaussianProfile, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul, C] using h

#print axioms gaussianProfile_le

private theorem rayProfile_quadratic_error (j : Fin 2) (X : Boson 2) (t : ℝ) :
    ‖gaussianProfile (widths j) (t • X) - 1‖ ≤
      (((widths j).1 : ℝ) * invariantS (trialCoordinates X) / 2) * ‖t ^ 2‖ := by
  let w := widths j
  let C := (w.1 : ℝ) * invariantS (trialCoordinates X) / 2
  let f (n : ProfileSphere) := Real.exp (-profileQuadratic w n (trialCoordinates (t • X)) / 2)
  have hf (n : ProfileSphere) : 1 - C * t ^ 2 ≤ f n ∧ f n ≤ 1 := by
    have h := profileQuadratic_bounds w (widths_bounds j).2 n (trialCoordinates X)
    have hnonneg : 0 ≤ profileQuadratic w n (trialCoordinates X) := by
      have hb : 0 ≤ (w.2 : ℝ) := by
        dsimp only [w]
        rw [(widths_bounds j).1]
        positivity
      exact (mul_nonneg hb (invariantS_nonneg _)).trans h.1
    have hu := mul_le_mul_of_nonneg_left h.2 (sq_nonneg t)
    unfold f
    rw [trialCoordinates_smul, profileQuadratic_smul]
    constructor
    · refine le_trans ?_ (Real.add_one_le_exp _)
      dsimp only [C]
      linarith only [hu]
    · exact Real.exp_le_one_iff.mpr (by
        have hh := mul_nonneg (sq_nonneg t) hnonneg
        linarith only [hh])
  have hInt : Integrable f profileSphereMeasure := profileIntegrable w (t • X)
  have hlow := integral_mono (integrable_const (1 - C * t ^ 2)) hInt (fun n => (hf n).1)
  have hupp := integral_mono hInt (integrable_const (1 : ℝ)) (fun n => (hf n).2)
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hlow hupp
  change _ ≤ ∫ n, f n ∂profileSphereMeasure at hlow
  change ‖(∫ n, f n ∂profileSphereMeasure) - 1‖ ≤ C * ‖t ^ 2‖
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hupp), Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg t)]
  linarith only [hlow]

/-- The ray derivative is zero because the normalized profile has quadratic error at the origin. -/
theorem gaussianProfile_hasDerivAt_zero (j : Fin 2) (X : Boson 2) :
    HasDerivAt (fun t : ℝ => gaussianProfile (widths j) (t • X)) 0 0 := by
  have h : (fun t : ℝ => gaussianProfile (widths j) (t • X) - 1) =O[𝓝 0] (fun t : ℝ => t ^ 2) :=
    isBigO_iff.mpr ⟨_, Eventually.of_forall (rayProfile_quadratic_error j X)⟩
  have hh := h.trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by decide))
  apply hasDerivAt_iff_isLittleO.mpr
  simpa only [zero_smul, gaussianProfile_zero, smul_zero, sub_zero, pow_one] using hh

#print axioms gaussianProfile_hasDerivAt_zero

def originalGaussianTrial (M : AlgebraData 2) (v : Fermion 2) : Boson 2 → Fermion 2 :=
  trial (invariantS ∘ trialCoordinates) (invariantU ∘ trialCoordinates)
    (originalTrialCore M v) gaussianProfile

end
end FCP.BFSSFixed52
