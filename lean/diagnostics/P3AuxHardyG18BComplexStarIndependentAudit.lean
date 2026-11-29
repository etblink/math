import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18BComplexStarCommutant
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18BIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18B

theorem pairedComplexStarCommutantAudit (T : Matrix SpinIndex SpinIndex ℂ)
    (hc : ∀ i : SpaceIndex, i ≠ 8 →
      T * (pairedAlgebraData.gamma i * pairedAlgebraData.gamma 8).map Complex.ofReal =
        (pairedAlgebraData.gamma i * pairedAlgebraData.gamma 8).map Complex.ofReal * T) :
    ∃ z : ℂ, T = z • (1 : Matrix SpinIndex SpinIndex ℂ) := by
  apply complex_star_commutant_scalar pairedAlgebraData.gamma pairedAlgebraData.gamma_clifford T
  intro i
  by_cases hi : i = 8
  · subst i
    rw [OAI.BFSSGamma.gamma_sq pairedAlgebraData.gamma pairedAlgebraData.gamma_clifford]
    have hOne : (1 : GammaMatrix).map Complex.ofReal =
        (1 : Matrix SpinIndex SpinIndex ℂ) := by
      apply Matrix.ext
      intro a b
      by_cases hab : a = b
      · subst b
        rw [Matrix.map_apply, Matrix.one_apply_eq, Matrix.one_apply_eq, Complex.ofReal_one]
      · rw [Matrix.map_apply, Matrix.one_apply_ne hab, Matrix.one_apply_ne hab, Complex.ofReal_zero]
    rw [hOne, mul_one, one_mul]
  · exact hc i hi

#print axioms pairedComplexStarCommutantAudit
end
end FCP.BFSSP3AuxHardyG18BIndependent
