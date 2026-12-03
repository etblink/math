import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD54CompactJointGraphAction

/-! Independent source consumer of compact rotation transport on the original joint graph. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD54Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AU
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32
open FCP.BFSSP3AuxHardyG18HBD34 FCP.BFSSP3AuxHardyG18HBD54
open scoped BigOperators Matrix.Norms.L2Operator

theorem original_compact_rotated_joint_graph_mem (g : pairedCompactRotationGroup)
    (x : FullL2 2) (z : SpinIndex → FullL2 2)
    (h : (x, z) ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData) :
    (pairedRotationL2 (g : RotationAmbient) x,
      fun b => ∑ c : SpinIndex, (↑(pairedRotationSpinMatrix (g : RotationAmbient) b c) : ℂ) •
        pairedRotationL2 (g : RotationAmbient) (z c)) ∈
      originalMinimalClosedGraph pairedAlgebraData pairedGaugeData :=
  pairedRotationGraphAction_mem_physicalClosedGraph g h

#print axioms original_compact_rotated_joint_graph_mem
end
end FCP.BFSSP3AuxHardyG18HBD54Independent
