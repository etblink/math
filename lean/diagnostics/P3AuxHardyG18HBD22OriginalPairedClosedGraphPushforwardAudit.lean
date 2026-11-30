import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD22PairedClosedGraphPushforward

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD22Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7
open FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD21
open FCP.BFSSP3AuxHardyG18HBD22
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem original_paired_closed_graph_pushforward (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (u : FullL2 2) (y : SpinIndex → FullL2 2)
    (h : (u, y) ∈ pairedAlgebraData.fullClosedGraph) :
    (pairedPlaneL2Action i t u,
      fun β : SpinIndex =>
        ∑ α : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t β α) : ℂ) •
          pairedPlaneL2Action i t (y α)) ∈ pairedAlgebraData.fullClosedGraph :=
  pairedPlaneGraphPushforward_closed i hi t h

#print axioms original_paired_closed_graph_pushforward
end
end FCP.BFSSP3AuxHardyG18HBD22Independent
