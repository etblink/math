import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD15PairedKineticCovariance

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD15Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD15
open scoped BigOperators

private def sourceKinetic (α : SpinIndex) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 :=
  ∑ k : SpaceIndex, ∑ C : ColorIndex 2, ∑ b : SpinIndex,
    (-Complex.I * (pairedAlgebraData.gamma k α b : ℂ)) •
      ((pairedAlgebraData.fermionAction b C).comp (AlgebraData.coordinateDerivative (N := 2) k C))

set_option maxRecDepth 4096 in
theorem original_paired_kinetic_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (α : SpinIndex) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (sourceKinetic α f) =
      ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
        sourceKinetic ν (pairedPlaneCoreAction i t f) :=
  pairedKinetic_covariance i hi t α f

#print axioms original_paired_kinetic_covariance
end
end FCP.BFSSP3AuxHardyG18HBD15Independent
