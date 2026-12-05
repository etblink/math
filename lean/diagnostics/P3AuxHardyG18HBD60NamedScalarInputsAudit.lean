import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60NamedScalarInputs

/-! Apply the qualified scalar interface only to the named original inputs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputsIndependent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD37
open FCP.BFSSP3AuxHardyG18HBD60BosonScalarInterface
open FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputs

theorem paired_named_diagonal_eq {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2)
    (hJ : ∀ x : Boson 2,
      originalFourPlaneGeneratorValue pairedAlgebraData f x = (2 : ℂ) • f x) :
    (∫ x, diagonalInput pairedAlgebraData ε f x ∂originalBosonMeasure).re =
      2 * massValue hε f +
        (∫ x, cutoffInput pairedAlgebraData ε f x ∂originalBosonMeasure).re :=
  original_boson_integrated_diagonal
    (diagonalInput pairedAlgebraData ε f) (cutoffInput pairedAlgebraData ε f)
    (massInput ε f) (massValue hε f)
    (diagonalInput_pointwise pairedAlgebraData ε f hJ)
    (massInput_integrable hε f) (cutoffInput_integrable pairedAlgebraData hε f)
    (massInput_integral_eq hε f)

#print axioms paired_named_diagonal_eq
end
end FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputsIndependent
