import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD27PairedPhysicalClosedGraphTransport

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD27Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AU
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD27
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem original_paired_physical_closed_graph_transport (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (u : FullL2 2) (y : SpinIndex → FullL2 2)
    (h : (u, y) ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData) :
    (pairedPlaneL2Action i t u,
      fun β : SpinIndex =>
        ∑ α : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t β α) : ℂ) •
          pairedPlaneL2Action i t (y α)) ∈
      originalMinimalClosedGraph pairedAlgebraData pairedGaugeData ∧
    ((pairedPlaneL2Action i t).symm u,
      fun α : SpinIndex =>
        ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
          (pairedPlaneL2Action i t).symm (y ν)) ∈
      originalMinimalClosedGraph pairedAlgebraData pairedGaugeData :=
  ⟨pairedPlaneGraphPushforward_mem_physicalClosedGraph i hi t h,
    pairedPlaneGraphPullback_mem_physicalClosedGraph i hi t h⟩

#print axioms original_paired_physical_closed_graph_transport
end
end FCP.BFSSP3AuxHardyG18HBD27Independent
