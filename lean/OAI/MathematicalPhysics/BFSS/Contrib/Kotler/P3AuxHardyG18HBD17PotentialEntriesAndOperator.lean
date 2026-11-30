import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD12PairedCoreOrbitalIntertwining
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD16PotentialGammaTwoContraction

/-! Spinor entries and literal operator terms for rotation of the original potential. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD17
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD12 FCP.BFSSP3AuxHardyG18HBD16
open scoped BigOperators Matrix.Norms.Operator

set_option maxRecDepth 4096 in
/-- The two forward orbital rows and the spin column of the literal potential coefficient. -/
theorem potential_gammaTwo_entry (M : AlgebraData 2) (i : SpaceIndex) (hi : i ≠ 8)
    (t : ℝ) (p q : SpaceIndex) (α β : SpinIndex) :
    (∑ ν : SpinIndex, (↑(realSpinPlaneRotation M i t ν α) : ℂ) *
      (↑(M.gammaTwo p q ν β) : ℂ)) =
      ∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ b : SpinIndex,
        ((↑(realSpatialPlaneRotation i t p k) : ℂ) *
          (↑(realSpatialPlaneRotation i t q l) : ℂ)) *
        ((↑(M.gammaTwo k l α b) : ℂ) * (↑(realSpinPlaneRotation M i t β b) : ℂ)) := by
  have h := potential_gammaTwo_contraction M i hi t p q
  simp only [Matrix.sum_mul, smul_mul_assoc] at h
  have hentry := congrArg (fun T : Matrix SpinIndex SpinIndex ℂ => T α β) h
  simpa only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum] using hentry

set_option maxRecDepth 4096 in
/-- Rotate the literal fermion-after-two-position operator of the source potential. -/
theorem paired_potential_operator_intertwining (i : SpaceIndex) (t : ℝ)
    (b : SpinIndex) (k l : SpaceIndex) (A B C : ColorIndex 2) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t
        (pairedAlgebraData.fermionAction b A
          (AlgebraData.position (N := 2) k B (AlgebraData.position (N := 2) l C f))) =
      ∑ a : SpinIndex, ∑ p : SpaceIndex, ∑ q : SpaceIndex,
        ((↑(realSpinPlaneRotation pairedAlgebraData i t a b) : ℂ) *
          ((↑(realSpatialPlaneRotation i t p k) : ℂ) *
            (↑(realSpatialPlaneRotation i t q l) : ℂ))) •
        pairedAlgebraData.fermionAction a A
          (AlgebraData.position (N := 2) p B
            (AlgebraData.position (N := 2) q C (pairedPlaneCoreAction i t f))) := by
  rw [pairedPlaneCoreAction_fermionAction, ← realSpinPlaneRotation_map pairedAlgebraData i t,
    pairedPlaneCoreAction_position i t k B (AlgebraData.position (N := 2) l C f),
    pairedPlaneCoreAction_position i t l C f]
  simp only [Matrix.map_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]

#print axioms potential_gammaTwo_entry
#print axioms paired_potential_operator_intertwining
end
end FCP.BFSSP3AuxHardyG18HBD17
