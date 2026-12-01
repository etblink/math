import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD25PairedFermionFiberGaugeCommutation

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD25Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD25

set_option maxRecDepth 4096 in
theorem original_paired_fiber_gauge_commutes (i : SpaceIndex) (t : ℝ)
    (g : GaugeGroup 2) (v : Fermion 2) :
    pairedGaugeData.fermion g (NormedSpace.exp ((t : ℂ) • planeK pairedAlgebraData i) v) =
        NormedSpace.exp ((t : ℂ) • planeK pairedAlgebraData i) (pairedGaugeData.fermion g v) ∧
      pairedGaugeData.fermion g ((planeFiber pairedAlgebraData i t).symm v) =
        (planeFiber pairedAlgebraData i t).symm (pairedGaugeData.fermion g v) := by
  constructor
  · simpa only [planeFiber_apply] using pairedPlaneFiber_gauge_commutes i t g v
  · exact pairedPlaneFiber_symm_gauge_commutes i t g v

#print axioms original_paired_fiber_gauge_commutes
end
end FCP.BFSSP3AuxHardyG18HBD25Independent
