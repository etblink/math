import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD55JointGraphHaarAverage

/-! Independent source consumer matching the original spin average to its joint graph output. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD55Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AU
open FCP.BFSSP3AuxHardyG18HBD47 FCP.BFSSP3AuxHardyG18HBD55

set_option maxHeartbeats 600000 in
theorem original_spin_average_joint_graph_pair (x : SpinIndex → FullL2 2)
    (z : SpinIndex → SpinIndex → FullL2 2)
    (h : ∀ b, (x b, z b) ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData)
    (a : SpinIndex) :
    (pairedSpinColumnAverage x a, (pairedGraphColumnAverage (fun b => (x b, z b)) a).2) ∈
      originalMinimalClosedGraph pairedAlgebraData pairedGaugeData := by
  have hgraph := pairedGraphColumnAverage_mem_physicalClosedGraph (fun b => (x b, z b)) h a
  have hfst : (pairedGraphColumnAverage (fun b => (x b, z b)) a).1 = pairedSpinColumnAverage x a :=
    pairedGraphColumnAverage_fst (fun b => (x b, z b)) a
  rw [← hfst]
  exact hgraph

#print axioms original_spin_average_joint_graph_pair
end
end FCP.BFSSP3AuxHardyG18HBD55Independent
