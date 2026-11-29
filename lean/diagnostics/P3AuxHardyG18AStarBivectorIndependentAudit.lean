import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18AStarBivectorCommutant
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18AIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18A

/-- The eight actual paired gamma half-turns suffice. -/
theorem pairedStarCommutantAudit (T : GammaMatrix)
    (hc : ∀ i : SpaceIndex, i ≠ 8 →
      T * (pairedAlgebraData.gamma i * pairedAlgebraData.gamma 8) =
        (pairedAlgebraData.gamma i * pairedAlgebraData.gamma 8) * T) :
    T = (Matrix.trace T / 16) • (1 : GammaMatrix) := by
  apply star_commutant_scalar pairedAlgebraData.gamma pairedAlgebraData.gamma_clifford T
  intro i
  by_cases hi : i = 8
  · subst i
    rw [OAI.BFSSGamma.gamma_sq pairedAlgebraData.gamma pairedAlgebraData.gamma_clifford,
      mul_one, one_mul]
  · exact hc i hi

#print axioms pairedStarCommutantAudit
end
end FCP.BFSSP3AuxHardyG18AIndependent
