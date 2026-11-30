import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD21PairedClosedGraphPullback

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD21Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7
open FCP.BFSSP3AuxHardyG18HBD20
open scoped BigOperators
open FCP.BFSSP3AuxHardyG18HBD21

set_option maxRecDepth 4096 in
theorem original_paired_closed_graph_pullback (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (u : FullL2 2) (y : SpinIndex → FullL2 2)
    (h : (u, y) ∈ pairedAlgebraData.fullClosedGraph) :
    ((pairedPlaneL2Action i t).symm u,
      fun α : SpinIndex =>
        ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
          (pairedPlaneL2Action i t).symm (y ν)) ∈ pairedAlgebraData.fullClosedGraph :=
  pairedPlaneGraphPullback_closed i hi t h

#print axioms original_paired_closed_graph_pullback
end
end FCP.BFSSP3AuxHardyG18HBD21Independent
