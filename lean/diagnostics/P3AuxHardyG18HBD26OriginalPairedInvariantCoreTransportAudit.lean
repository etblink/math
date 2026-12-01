import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD26PairedInvariantCoreTransport

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD26Independent
noncomputable section
open OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSSU2GaugeG4J FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD26

set_option maxRecDepth 4096 in
theorem original_paired_invariant_core_transport (i : SpaceIndex) (t : ℝ)
    (f : pairedGaugeData.invariantCore) :
    coreToL2 (pairedPlaneCoreAction i t f.val) ∈ pairedGaugeData.physicalSpace ∧
      coreToL2 ((pairedPlaneCoreAction i t).symm f.val) ∈ pairedGaugeData.physicalSpace := by
  constructor
  · exact pairedPlaneCoreAction_mem_invariantCore i t (f := f.val) f.prop
  · exact pairedPlaneCoreAction_symm_mem_invariantCore i t (f := f.val) f.prop

#print axioms original_paired_invariant_core_transport
end
end FCP.BFSSP3AuxHardyG18HBD26Independent
