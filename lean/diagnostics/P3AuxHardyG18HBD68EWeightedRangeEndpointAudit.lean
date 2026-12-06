import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68EWeightedRangeEndpoint
import diagnostics.P3AuxHardyG18HBD68DSecondChargeHardyTransferAudit

/-! Discharge RD1A's aggregate Hardy premise for the original Haar-fixed weighted trial. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD68EIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSRD1A FCP.BFSSRD1B
open FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift
open FCP.BFSSP3AuxRADC3OriginalPhysicalWeightedChargeGraph
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD35
open FCP.BFSSP3AuxHardyG18HBD68DIndependent FCP.BFSSP3AuxHardyG18HBD68E

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

attribute [local irreducible] pairedAlgebraData pairedGaugeData pairedRotationHaarProjection

theorem original_fixed_aggregate_regulatedHardy {ε : ℝ} (hε : 0 < ε)
    (u : (H₀).domain)
    (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2)) :
    ‖originalReciprocalHilbertOutputCLM hε (T₀ (X₀ u))‖ ^ 2 ≤
      16 * regulatedHardyConstant * ‖H₀ u‖ ^ 2 :=
  paired_aggregate_hardy hε regulatedHardyConstant u
    (original_fixed_second_charge_regulatedHardy hε u hu)

#print axioms original_fixed_aggregate_regulatedHardy

theorem original_kernel_of_fixed_weighted_trial {ε : ℝ} (hε : 0 < ε)
    (t : (T₀).domain) (ht : ‖(t : P₀)‖ = 1)
    (z : PiLp 2 (fun _ : SpinIndex => FullL2 2))
    (hz : ((t : P₀), z) ∈
      (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph)
    (hfix : pairedRotationHaarProjection ((t : P₀) : FullL2 2) = ((t : P₀) : FullL2 2)) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      1 - regulatedHardyConstant * (‖z‖ ^ 2 / 16) ≤ ‖(k : P₀)‖ ^ 2 :=
  pairedKernel_of_fixed_weighted_trial_of_aggregate hε t ht z hz hfix
    (original_fixed_aggregate_regulatedHardy hε)

#print axioms original_kernel_of_fixed_weighted_trial
end
end FCP.BFSSP3AuxHardyG18HBD68EIndependent
