import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD13KineticGammaContraction

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD13Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD13
open scoped BigOperators Matrix.Norms.Operator

set_option maxRecDepth 4096 in
theorem original_paired_kinetic_gamma_row (i : SpaceIndex) (hi : i ≠ 8)
    (t : ℝ) (j : SpaceIndex) :
    ((realSpinPlaneRotation pairedAlgebraData i t).transpose.map Complex.ofReal) *
        (pairedAlgebraData.gamma j).map Complex.ofReal =
      (∑ k : SpaceIndex, (↑(realSpatialPlaneRotation i t j k) : ℂ) •
        (pairedAlgebraData.gamma k).map Complex.ofReal) *
        ((realSpinPlaneRotation pairedAlgebraData i t).transpose.map Complex.ofReal) :=
  kinetic_gamma_contraction pairedAlgebraData i hi t j

#print axioms original_paired_kinetic_gamma_row
end
end FCP.BFSSP3AuxHardyG18HBD13Independent
