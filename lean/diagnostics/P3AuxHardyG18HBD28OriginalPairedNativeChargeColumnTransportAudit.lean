import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD28PairedNativeChargeColumnTransport

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD28Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD28
open scoped BigOperators

local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData

set_option maxRecDepth 4096 in
theorem original_paired_native_charge_column_transport (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (u : (T₀).domain) :
    (∃ v : (T₀).domain,
      (((v : pairedGaugeData.physicalSpace) : FullL2 2), originalMinimalHilbertOutputEquiv (T₀ v)) =
        (pairedPlaneL2Action i t ((u : pairedGaugeData.physicalSpace) : FullL2 2),
          fun β : SpinIndex => ∑ α : SpinIndex,
            (↑(realSpinPlaneRotation pairedAlgebraData i t β α) : ℂ) •
              pairedPlaneL2Action i t (originalMinimalHilbertOutputEquiv (T₀ u) α))) ∧
    (∃ v : (T₀).domain,
      (((v : pairedGaugeData.physicalSpace) : FullL2 2), originalMinimalHilbertOutputEquiv (T₀ v)) =
        ((pairedPlaneL2Action i t).symm ((u : pairedGaugeData.physicalSpace) : FullL2 2),
          fun α : SpinIndex => ∑ ν : SpinIndex,
            (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
              (pairedPlaneL2Action i t).symm (originalMinimalHilbertOutputEquiv (T₀ u) ν))) :=
  ⟨pairedPlanePushforward_nativeChargeColumn i hi t u, pairedPlanePullback_nativeChargeColumn i hi t u⟩

#print axioms original_paired_native_charge_column_transport
end
end FCP.BFSSP3AuxHardyG18HBD28Independent
