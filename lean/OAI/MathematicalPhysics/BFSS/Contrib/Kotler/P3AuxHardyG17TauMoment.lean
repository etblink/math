import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG16TauCoefficientJoin

/-! G17: weighted integral of the original four-plane tau action. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG17TauMoment
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyG16TauCoefficientJoin
open MeasureTheory
open scoped BigOperators

/-- Express the qualified coordinate weights as radial and ninth-axis terms. -/
theorem originalHardyTau_fourPlane_radial_norm_sq (M : AlgebraData 2)
    (X : Boson 2) (v : Fermion 2) :
    (∑ α : SpinIndex,
      ‖(∑ t : Fin 4, originalHardyTau M (planeLeft t) (planeRight t) α X) v‖ ^ 2) =
    ((61 / 1568 : ℝ) * ‖X‖ ^ 2 -
      (45 / 1568 : ℝ) * ∑ A : ColorIndex 2, (X (8, A)) ^ 2) * ‖v‖ ^ 2 := by
  have hnorm :
      ‖X‖ ^ 2 = ∑ A : ColorIndex 2, ∑ k : SpaceIndex, (X (k, A)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type_right]
    simp only [Real.norm_eq_abs, sq_abs]
  have hweight (k : SpaceIndex) :
      (if k = 8 then (16 / 1568 : ℝ) else 61 / 1568) =
        (61 / 1568 : ℝ) - (if k = 8 then 45 / 1568 else 0) := by
    by_cases hk : k = 8
    · norm_num [hk]
    · simp [hk]
  have hcolor (A : ColorIndex 2) :
      (∑ k : SpaceIndex,
        (if k = 8 then (16 / 1568 : ℝ) else 61 / 1568) * (X (k, A)) ^ 2) =
      (61 / 1568 : ℝ) * (∑ k : SpaceIndex, (X (k, A)) ^ 2) -
        (45 / 1568 : ℝ) * (X (8, A)) ^ 2 := by
    simp_rw [hweight, sub_mul, ite_mul, zero_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [originalHardyTau_fourPlane_weighted_norm_sq]
  simp_rw [hcolor]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hnorm]

/-- The ninth-axis share of the weighted radial moment determines the tau integral. -/
theorem originalHardyTau_weighted_integral (M : AlgebraData 2)
    (w : Boson 2 → ℝ) (η : Boson 2 → Fermion 2)
    (hr : Integrable (fun X => w X * ‖X‖ ^ 2 * ‖η X‖ ^ 2))
    (h9 : Integrable (fun X => w X * (∑ A : ColorIndex 2, (X (8, A)) ^ 2) * ‖η X‖ ^ 2))
    (hiso : (∫ X, w X * (∑ A : ColorIndex 2, (X (8, A)) ^ 2) * ‖η X‖ ^ 2) =
      (∫ X, w X * ‖X‖ ^ 2 * ‖η X‖ ^ 2) / 9) :
    (∫ X, w X * (∑ α : SpinIndex,
      ‖(∑ t : Fin 4, originalHardyTau M (planeLeft t) (planeRight t) α X) (η X)‖ ^ 2)) =
    (1 / 28 : ℝ) * ∫ X, w X * ‖X‖ ^ 2 * ‖η X‖ ^ 2 := by
  have hpoint (X : Boson 2) :
      w X * (∑ α : SpinIndex,
        ‖(∑ t : Fin 4, originalHardyTau M (planeLeft t) (planeRight t) α X) (η X)‖ ^ 2) =
      (61 / 1568 : ℝ) * (w X * ‖X‖ ^ 2 * ‖η X‖ ^ 2) -
        (45 / 1568 : ℝ) * (w X * (∑ A : ColorIndex 2, (X (8, A)) ^ 2) * ‖η X‖ ^ 2) := by
    rw [originalHardyTau_fourPlane_radial_norm_sq]
    ring
  simp_rw [hpoint]
  rw [integral_sub (hr.const_mul (61 / 1568 : ℝ)) (h9.const_mul (45 / 1568 : ℝ)),
    integral_const_mul, integral_const_mul, hiso]
  ring

#print axioms originalHardyTau_fourPlane_radial_norm_sq
#print axioms originalHardyTau_weighted_integral
end
end FCP.BFSSP3AuxHardyG17TauMoment
