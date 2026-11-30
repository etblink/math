import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD3SpinColorExponential
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Exponentiate the original gamma commutator in the signed spatial plane. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD5
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HA FCP.BFSSP3AuxHardyG18HBD3
open scoped BigOperators

abbrev SpinMatrix := Matrix SpinIndex SpinIndex ℂ

private def complexify : GammaMatrix →+* SpinMatrix :=
  Complex.ofRealHom.mapMatrix

def complexSourceGamma (M : AlgebraData 2) (k : SpaceIndex) : SpinMatrix :=
  complexify (M.gamma k)

/-- On spatial columns the generator sends axis 8 to axis i and axis i to minus axis 8. -/
def spatialPlaneGenerator (i : SpaceIndex) : Matrix SpaceIndex SpaceIndex ℂ :=
  Matrix.single i 8 1 - Matrix.single 8 i 1

private theorem single_column_sum (r s k : SpaceIndex) (g : SpaceIndex → SpinMatrix) :
    (∑ l : SpaceIndex, Matrix.single r s (1 : ℂ) l k • g l) =
      if k = s then g r else 0 := by
  by_cases h : k = s
  · subst k
    simp only [Matrix.single_apply, eq_self, and_true, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · have hz (l : SpaceIndex) : Matrix.single r s (1 : ℂ) l k = 0 :=
      Matrix.single_apply_of_col_ne r l (Ne.symm h) (1 : ℂ)
    simp only [hz, zero_smul, Finset.sum_const_zero, ite_eq_right h]

set_option maxRecDepth 4096 in
private theorem source_gamma_commutator (M : AlgebraData 2) (i : SpaceIndex)
    (hi : i ≠ 8) (k : SpaceIndex) :
    complexify (M.sourceSpinPlaneGenerator i 8) * complexSourceGamma M k -
        complexSourceGamma M k * complexify (M.sourceSpinPlaneGenerator i 8) =
      ∑ l : SpaceIndex, spatialPlaneGenerator i l k • complexSourceGamma M l := by
  have hcolumn :
      (∑ l : SpaceIndex, spatialPlaneGenerator i l k • complexSourceGamma M l) =
        (if k = 8 then complexSourceGamma M i else 0) -
          (if k = i then complexSourceGamma M 8 else 0) := by
    simp only [spatialPlaneGenerator, Matrix.sub_apply, sub_smul,
      Finset.sum_sub_distrib, single_column_sum]
  let K := M.sourceSpinPlaneGenerator i 8
  change complexify K * complexify (M.gamma k) - complexify (M.gamma k) * complexify K = _
  calc
    _ = complexify (K * M.gamma k - M.gamma k * K) := by
      rw [map_sub complexify, map_mul complexify K (M.gamma k),
        map_mul complexify (M.gamma k) K]
    _ = complexify (if k = 8 then M.gamma i else if k = i then -M.gamma 8 else 0) :=
      congrArg (fun C : GammaMatrix => complexify C) (M.sourceSpinPlane_comm_gamma_all i 8 k hi)
    _ = _ := by
      rw [hcolumn]
      by_cases hk8 : k = 8
      · have hki : k ≠ i := fun h => hi (h.symm.trans hk8)
        simp only [ite_eq_left hk8, ite_eq_right hki, sub_zero, complexSourceGamma]
      · by_cases hki : k = i
        · simp only [ite_eq_right hk8, ite_eq_left hki, map_neg complexify, zero_sub,
            complexSourceGamma]
        · simp only [ite_eq_right hk8, ite_eq_right hki, map_zero complexify, sub_zero]


open scoped Matrix.Norms.Operator in
theorem scaled_source_gamma_commutator (M : AlgebraData 2) (i : SpaceIndex)
    (hi : i ≠ 8) (t : ℝ) (k : SpaceIndex) :
    spinPlaneCoefficient M i t * complexSourceGamma M k -
        complexSourceGamma M k * spinPlaneCoefficient M i t =
      ∑ l : SpaceIndex, ((t : ℂ) • spatialPlaneGenerator i) l k • complexSourceGamma M l := by
  change ((t : ℂ) • complexify (M.sourceSpinPlaneGenerator i 8)) * complexSourceGamma M k -
      complexSourceGamma M k * ((t : ℂ) • complexify (M.sourceSpinPlaneGenerator i 8)) =
    ∑ l : SpaceIndex, ((t : ℂ) * spatialPlaneGenerator i l k) • complexSourceGamma M l
  exact scale_commutator (complexify (M.sourceSpinPlaneGenerator i 8))
    (complexSourceGamma M) (fun l => spatialPlaneGenerator i l k)
    (t : ℂ) k (source_gamma_commutator M i hi k)

open scoped Matrix.Norms.Operator in
/-- The matrix acting on gamma indices uses the same plane and angle as the spin coefficient. -/
theorem finite_source_gamma_intertwining (M : AlgebraData 2) (i : SpaceIndex)
    (hi : i ≠ 8) (t : ℝ) (k : SpaceIndex) :
    NormedSpace.exp (spinPlaneCoefficient M i t) * complexSourceGamma M k =
      (∑ l : SpaceIndex, NormedSpace.exp ((t : ℂ) • spatialPlaneGenerator i) l k •
        complexSourceGamma M l) * NormedSpace.exp (spinPlaneCoefficient M i t) := by
  let hcomplete : CompleteSpace SpinMatrix :=
    inferInstanceAs (CompleteSpace (SpinIndex → SpinIndex → ℂ))
  exact finite_exponential_intertwine (spinPlaneCoefficient M i t) (complexSourceGamma M)
    ((t : ℂ) • spatialPlaneGenerator i) (scaled_source_gamma_commutator M i hi t) k

#print axioms scaled_source_gamma_commutator
#print axioms finite_source_gamma_intertwining
end
end FCP.BFSSP3AuxHardyG18HBD5
