import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD19PairedChargeCovariance

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD19Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD15
open scoped BigOperators
open FCP.BFSSP3AuxHardyG18HBD18 FCP.BFSSP3AuxHardyG18HBD19

private def auditCharge {N : ℕ} (M : AlgebraData N) (α : SpinIndex) :
    SmoothCore N →ₗ[ℂ] SmoothCore N :=
  sourceKinetic M α + literalPotential M α

private theorem charge_eq_auditCharge {N : ℕ} (M : AlgebraData N) (α : SpinIndex) :
    M.charge α = auditCharge M α :=
  rfl

set_option maxRecDepth 4096 in
theorem original_paired_charge_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (α : SpinIndex) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (auditCharge pairedAlgebraData α f) =
      ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
        auditCharge pairedAlgebraData ν (pairedPlaneCoreAction i t f) := by
  have h (ν : SpinIndex) : pairedAlgebraData.charge ν = auditCharge pairedAlgebraData ν :=
    charge_eq_auditCharge pairedAlgebraData ν
  simpa only [h] using pairedCharge_covariance i hi t α f

#print axioms original_paired_charge_covariance
end
end FCP.BFSSP3AuxHardyG18HBD19Independent
