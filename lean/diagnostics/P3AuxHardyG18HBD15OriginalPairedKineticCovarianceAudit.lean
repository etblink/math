import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD15PairedKineticCovariance

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD15Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD15
open scoped BigOperators

private def literalKinetic {N : ℕ} (M : AlgebraData N) (α : SpinIndex) :
    SmoothCore N →ₗ[ℂ] SmoothCore N :=
  ∑ k : SpaceIndex, ∑ C : ColorIndex N, ∑ b : SpinIndex,
    (-Complex.I * (M.gamma k α b : ℂ)) •
      ((M.fermionAction b C).comp (AlgebraData.coordinateDerivative (N := N) k C))

private theorem sourceKinetic_eq_literalKinetic {N : ℕ} (M : AlgebraData N) (α : SpinIndex) :
    sourceKinetic M α = literalKinetic M α :=
  rfl

set_option maxRecDepth 4096 in
theorem original_paired_kinetic_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (α : SpinIndex) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (literalKinetic pairedAlgebraData α f) =
      ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
        literalKinetic pairedAlgebraData ν (pairedPlaneCoreAction i t f) := by
  have h (ν : SpinIndex) : pairedKinetic ν = literalKinetic pairedAlgebraData ν :=
    sourceKinetic_eq_literalKinetic pairedAlgebraData ν
  simpa only [h] using pairedKinetic_covariance i hi t α f

#print axioms original_paired_kinetic_covariance
end
end FCP.BFSSP3AuxHardyG18HBD15Independent
