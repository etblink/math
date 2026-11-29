import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG16FrobeniusRefolding
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG15OriginalTauCoefficientNormReduction

/-! G16 D1B3 joins the literal Frobenius coefficients to the four-plane tau norm. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG16TauCoefficientJoin
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG2OriginalPlaneCoefficientTrace
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR
open FCP.BFSSP3AuxHardyG15OriginalTauCoefficientNormReduction
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyG16FrobeniusRefolding
open scoped BigOperators

/-- The G15 entrywise coefficient square summed over spin and color. -/
theorem originalHardyY_fourPlane_entry_sq (M : AlgebraData 2) (X : Boson 2) :
    (∑ α : SpinIndex, ∑ p : AlgebraData.FermionIndex 2,
      (∑ t : Fin 4, originalHardyY M (planeLeft t) (planeRight t) X p.2 α p.1) ^ 2) =
    ∑ A : ColorIndex 2,
      Matrix.trace
        ((∑ t : Fin 4, originalHardyY M (planeLeft t) (planeRight t) X A).transpose *
          ∑ t : Fin 4, originalHardyY M (planeLeft t) (planeRight t) X A) := by
  simp only [Fintype.sum_prod_type_right, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sum_apply, pow_two]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- Exact action norm of the four-plane tau sum for the original coefficients. -/
theorem originalHardyTau_fourPlane_weighted_norm_sq (M : AlgebraData 2) (X : Boson 2) (v : Fermion 2) :
    (∑ α : SpinIndex,
      ‖(∑ t : Fin 4, originalHardyTau M (planeLeft t) (planeRight t) α X) v‖ ^ 2) =
    (∑ A : ColorIndex 2, ∑ k : SpaceIndex,
      (if k = (8 : SpaceIndex) then (16 : ℝ) / 1568 else 61 / 1568) *
        (X (k, A)) ^ 2) * ‖v‖ ^ 2 := by
  rw [originalHardyTau_fourPlane_sum_norm_sq M planeLeft planeRight X v,
    originalHardyY_fourPlane_entry_sq M X]
  simp_rw [originalHardyY_fourPlane_frobenius, Finset.mul_sum, ← mul_assoc,
    ← frobeniusWeight_exact, tauHalfWeight_exact]

#print axioms originalHardyY_fourPlane_entry_sq
#print axioms originalHardyTau_fourPlane_weighted_norm_sq
end
end FCP.BFSSP3AuxHardyG16TauCoefficientJoin
