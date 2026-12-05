import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD66AOriginalFockTransport

/-! The original quarter turn in (1,8) transports the literal (0,8) Fock quadratic to (0,1). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD66AIndependent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD24 FCP.BFSSP3AuxHardyG18HBD66A
open FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant

attribute [local irreducible] originalColorQuadratic planeK

theorem original_zero_one_color_quadratic :
    (planeUnitary pairedAlgebraData 1 (Real.pi / 2) : Op) *
        originalColorQuadratic
          (Matrix.of fun a b => pairedAlgebraData.sourceSpinPlaneGenerator 0 8 a b / 2) *
        star (planeUnitary pairedAlgebraData 1 (Real.pi / 2) : Op) =
      originalColorQuadratic
        (Matrix.of fun a b => pairedAlgebraData.sourceSpinPlaneGenerator 0 1 a b / 2) := by
  rw [← pairedPlaneK_eq_colorQuadratic 0]
  exact pairedNonStarFockGenerator 0 1 (by decide) (by decide) (by decide)

#print axioms original_zero_one_color_quadratic
end
end FCP.BFSSP3AuxHardyG18HBD66AIndependent
