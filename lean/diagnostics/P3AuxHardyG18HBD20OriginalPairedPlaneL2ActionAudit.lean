import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD20PairedPlaneL2Action

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD20Independent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2 coreToL2_ae)
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD20

set_option maxRecDepth 4096 in
theorem original_paired_planeL2Action_ae (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) :
    (pairedPlaneL2Action i t (coreToL2 f) : Boson 2 → Fermion 2) =ᵐ[volume]
      fun X => planeFiber pairedAlgebraData i t (f (orbitalPlaneIsometry i t X)) := by
  rw [pairedPlaneL2Action_core]
  filter_upwards [coreToL2_ae (pairedPlaneCoreAction i t f)] with X hX
  exact hX.trans (pairedPlaneCoreAction_apply i t f X)

set_option maxRecDepth 4096 in
theorem original_paired_planeL2Action_symm_ae (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) :
    ((pairedPlaneL2Action i t).symm (coreToL2 f) : Boson 2 → Fermion 2) =ᵐ[volume]
      fun X => (planeFiber pairedAlgebraData i t).symm (f ((orbitalPlaneIsometry i t).symm X)) := by
  rw [pairedPlaneL2Action_symm_core]
  filter_upwards [coreToL2_ae ((pairedPlaneCoreAction i t).symm f)] with X hX
  exact hX.trans (pairedPlaneCoreAction_symm_apply i t f X)

#print axioms original_paired_planeL2Action_ae
#print axioms original_paired_planeL2Action_symm_ae
end
end FCP.BFSSP3AuxHardyG18HBD20Independent
