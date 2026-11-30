import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD18PairedPotentialCovariance

/-! Covariance of the original paired supercharge on the smooth core. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD19
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD15
open scoped BigOperators
open FCP.BFSSP3AuxHardyG18HBD18

set_option maxRecDepth 4096 in
/-- Rotate the full original charge using the qualified covariance of both summands. -/
theorem pairedCharge_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (α : SpinIndex) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (pairedAlgebraData.charge α f) =
      ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
        pairedAlgebraData.charge ν (pairedPlaneCoreAction i t f) := by
  simp only [paired_charge_eq_kinetic_add, LinearMap.add_apply, map_add]
  simp only [pairedKinetic_covariance i hi t α f, pairedPotential_covariance i hi t α f]
  simp only [smul_add, Finset.sum_add_distrib]

#print axioms pairedCharge_covariance
end
end FCP.BFSSP3AuxHardyG18HBD19
