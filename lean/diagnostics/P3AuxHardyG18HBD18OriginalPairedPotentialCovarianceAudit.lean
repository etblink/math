import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD18PairedPotentialCovariance

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD18Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD15
open scoped BigOperators
open FCP.BFSSP3AuxHardyG18HBD18

private def auditPotential {N : ℕ} (M : AlgebraData N) (α : SpinIndex) :
    SmoothCore N →ₗ[ℂ] SmoothCore N :=
  ∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ A : ColorIndex N,
    ∑ B : ColorIndex N, ∑ C : ColorIndex N, ∑ b : SpinIndex,
      (((1 / 2 : ℝ) * M.structureConstant A B C * M.gammaTwo k l α b : ℝ) : ℂ) •
        ((M.fermionAction b A).comp
          ((AlgebraData.position (N := N) k B).comp (AlgebraData.position (N := N) l C)))

private theorem literalPotential_eq_auditPotential {N : ℕ} (M : AlgebraData N) (α : SpinIndex) :
    literalPotential M α = auditPotential M α :=
  rfl

set_option maxRecDepth 4096 in
theorem original_paired_potential_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (α : SpinIndex) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (auditPotential pairedAlgebraData α f) =
      ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
        auditPotential pairedAlgebraData ν (pairedPlaneCoreAction i t f) := by
  have h (ν : SpinIndex) : pairedPotential ν = auditPotential pairedAlgebraData ν :=
    (pairedPotential_eq_literalPotential ν).trans (literalPotential_eq_auditPotential pairedAlgebraData ν)
  simpa only [h] using pairedPotential_covariance i hi t α f

#print axioms original_paired_potential_covariance
end
end FCP.BFSSP3AuxHardyG18HBD18Independent
