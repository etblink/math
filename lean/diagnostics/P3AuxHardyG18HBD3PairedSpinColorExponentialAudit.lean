import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD3SpinColorExponential

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD3Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18HBD1 FCP.BFSSP3AuxHardyG18HBD3

theorem paired_plane_exp_entry (i : SpaceIndex) (t : ℝ)
    (a b : SpinIndex) (A B : ColorIndex 2) :
    NormedSpace.exp (planeCoefficients pairedAlgebraData i t)
      (pairedLabelEquiv (a, A)) (pairedLabelEquiv (b, B)) =
        if A = B then (NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t)) a b else 0 :=
  plane_exp_paired_entry pairedAlgebraData i t a b A B

#print axioms paired_plane_exp_entry
end
end FCP.BFSSP3AuxHardyG18HBD3Independent
