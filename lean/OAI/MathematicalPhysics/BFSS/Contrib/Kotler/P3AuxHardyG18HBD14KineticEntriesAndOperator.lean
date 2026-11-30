import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD12PairedCoreOrbitalIntertwining
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD13KineticGammaContraction

/-! The entrywise kinetic coefficient and the rotation of its literal composed operator. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD14
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7
open FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD12 FCP.BFSSP3AuxHardyG18HBD13
open scoped BigOperators Matrix.Norms.Operator

set_option maxRecDepth 4096 in
/-- The forward orbital row and spin column, in the scalar order of the kinetic sum. -/
theorem kinetic_gamma_entry (M : AlgebraData 2) (i : SpaceIndex) (hi : i ≠ 8)
    (t : ℝ) (j : SpaceIndex) (α β : SpinIndex) :
    (∑ ν : SpinIndex, (↑(realSpinPlaneRotation M i t ν α) : ℂ) * (↑(M.gamma j ν β) : ℂ)) =
      ∑ k : SpaceIndex, ∑ b : SpinIndex, (↑(realSpatialPlaneRotation i t j k) : ℂ) *
        ((↑(M.gamma k α b) : ℂ) * (↑(realSpinPlaneRotation M i t β b) : ℂ)) := by
  let S := (realSpinPlaneRotation M i t).transpose.map Complex.ofReal
  have h : S * (M.gamma j).map Complex.ofReal =
      (∑ k : SpaceIndex, (↑(realSpatialPlaneRotation i t j k) : ℂ) •
        (M.gamma k).map Complex.ofReal) * S :=
    kinetic_gamma_contraction M i hi t j
  rw [Matrix.sum_mul] at h
  simp only [smul_mul_assoc] at h
  have hentry := congrArg (fun A : Matrix SpinIndex SpinIndex ℂ => A α β) h
  simpa only [S, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum] using hentry

set_option maxRecDepth 4096 in
/-- Rotate the actual fermion-after-derivative operator used in the source kinetic term. -/
theorem paired_kinetic_operator_intertwining (i : SpaceIndex) (t : ℝ)
    (b : SpinIndex) (k : SpaceIndex) (C : ColorIndex 2) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t
        (pairedAlgebraData.fermionAction b C (AlgebraData.coordinateDerivative (N := 2) k C f)) =
      ∑ a : SpinIndex, ∑ l : SpaceIndex,
        ((↑(realSpinPlaneRotation pairedAlgebraData i t a b) : ℂ) *
          (↑(realSpatialPlaneRotation i t l k) : ℂ)) •
        pairedAlgebraData.fermionAction a C
          (AlgebraData.coordinateDerivative (N := 2) l C (pairedPlaneCoreAction i t f)) := by
  rw [pairedPlaneCoreAction_fermionAction, ← realSpinPlaneRotation_map pairedAlgebraData i t,
    pairedPlaneCoreAction_coordinateDerivative]
  simp only [Matrix.map_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]

#print axioms kinetic_gamma_entry
#print axioms paired_kinetic_operator_intertwining
end
end FCP.BFSSP3AuxHardyG18HBD14
