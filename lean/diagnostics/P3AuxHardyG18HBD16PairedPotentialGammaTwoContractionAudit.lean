import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD16PotentialGammaTwoContraction

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD16Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD16
open scoped BigOperators Matrix.Norms.Operator

set_option maxRecDepth 4096 in
theorem paired_potential_gammaTwo_contraction (i : SpaceIndex) (hi : i ≠ 8)
    (t : ℝ) (p q : SpaceIndex) :
    ((realSpinPlaneRotation pairedAlgebraData i t).transpose.map Complex.ofReal) *
        (pairedAlgebraData.gammaTwo p q).map Complex.ofReal =
      (∑ k : SpaceIndex, ∑ l : SpaceIndex,
        ((↑(realSpatialPlaneRotation i t p k) : ℂ) *
          (↑(realSpatialPlaneRotation i t q l) : ℂ)) •
            (pairedAlgebraData.gammaTwo k l).map Complex.ofReal) *
        ((realSpinPlaneRotation pairedAlgebraData i t).transpose.map Complex.ofReal) :=
  potential_gammaTwo_contraction pairedAlgebraData i hi t p q

#print axioms paired_potential_gammaTwo_contraction
end
end FCP.BFSSP3AuxHardyG18HBD16Independent
