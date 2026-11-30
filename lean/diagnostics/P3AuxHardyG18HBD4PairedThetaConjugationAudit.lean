import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD4PairedThetaConjugation

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD4Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD3 FCP.BFSSP3AuxHardyG18HBD4
open scoped BigOperators

set_option maxRecDepth 4096 in
theorem original_paired_theta_spin_column (i : SpaceIndex) (t : ℝ)
    (b : SpinIndex) (B : ColorIndex 2) :
    (planeUnitary pairedAlgebraData i t : Op) * pairedAlgebraData.theta b B *
        star (planeUnitary pairedAlgebraData i t : Op) =
      ∑ a : SpinIndex, NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) a b •
        pairedAlgebraData.theta a B :=
  paired_theta_conjugation i t b B

#print axioms original_paired_theta_spin_column
end
end FCP.BFSSP3AuxHardyG18HBD4Independent
