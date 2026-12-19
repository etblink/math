import BFSSFixed52GaussianVolume

/-! Standalone source extraction test. Keep this outside native imports. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace FCP.Fixed52VolumeProbe
open MeasureTheory Metric FCP.BFSSFixed52ScalarMargin FCP.BFSSFixed52OrientationMoment

abbrev colorDim (N : ℕ) : ℕ := N ^ 2 - 1
abbrev ColorIndex (N : ℕ) := Fin (colorDim N)
abbrev SpaceIndex := Fin 9
abbrev Boson (N : ℕ) := EuclideanSpace ℝ (SpaceIndex × ColorIndex N)
abbrev TrialColor := Fin 3
abbrev TrialCoordinates := SpaceIndex → TrialColor → ℝ
def trialCoordinates (X : Boson 2) : TrialCoordinates := fun i a => X (i, a)
def invariantS (x : TrialCoordinates) : ℝ := ∑ i : SpaceIndex, ∑ a : TrialColor, x i a ^ 2
def widths (i : Fin 2) : ℚ × ℚ :=
  if i = 0 then (29 / 10, 29 / 20) else (87 / 20, 29 / 20)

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


def gaussianProfile (w : ℚ × ℚ) (X : Boson 2) : ℝ :=
  ∫ n : ProfileSphere, Real.exp (-profileQuadratic w n (trialCoordinates X) / 2) ∂profileSphereMeasure


def coefficient (i j : Fin 2) : ℚ :=
  if i ≠ j then 7194070220800000 / 5817776480247527441163
  else if i = 0 then 5205248000000000000 / 471239894900049722734203
  else 84992000000000000 / 471239894900049722734203

private theorem exact_coeff (i j : Fin 2) :
    rationalOrientation (widths i).1 (29/20) (widths j).1 0 0 0 = coefficient i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem extracted_overlap (i j : Fin 2) :
    (∫ X : Boson 2, gaussianProfile (widths i) X * gaussianProfile (widths j) X) =
      gaussianCommonScale (29/20) * (coefficient i j : ℝ) := by
  have hw (k : Fin 2) : (widths k).2 = 29/20 ∧ 29/20 ≤ (widths k).1 := by
    fin_cases k <;> norm_num [widths]
  have he (k : Fin 2) : widths k = ((widths k).1, 29/20) := Prod.ext rfl (hw k).1
  rw [he i, he j, ← exact_coeff i j, ← show ((29/20 : ℚ) : ℝ) = 29/20 by norm_num]
  exact FCP.BFSSFixed52GaussianVolume.averaged_rational (by norm_num : (0 : ℚ) < 29/20)
    (hw i).2 (hw j).2

#print axioms extracted_overlap
end FCP.Fixed52VolumeProbe

