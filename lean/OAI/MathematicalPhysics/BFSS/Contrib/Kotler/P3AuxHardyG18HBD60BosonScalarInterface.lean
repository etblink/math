import OAI.MathematicalPhysics.BFSS.Core
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60ScalarIntegration

/-! Isolate specialization of the scalar integration theorem to the original bosonic measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60BosonScalarInterface
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD60ScalarIntegration

/-- The original bosonic volume, with no fermionic input in the interface. -/
def originalBosonMeasure : Measure (Boson 2) := volume

/-- Scalar integration on the literal original bosonic carrier, for arbitrary scalar inputs. -/
theorem original_boson_integrated_diagonal
    (t c : Boson 2 → ℂ) (m : Boson 2 → ℝ) (A : ℝ)
    (hp : ∀ x, t x = ((2 * m x : ℝ) : ℂ) + c x)
    (hm : Integrable m originalBosonMeasure) (hc : Integrable c originalBosonMeasure)
    (hA : (∫ x, m x ∂originalBosonMeasure) = A) :
    (∫ x, t x ∂originalBosonMeasure).re =
      2 * A + (∫ x, c x ∂originalBosonMeasure).re :=
  @integrate_diagonal_of_pointwise (Boson 2) _ originalBosonMeasure t c m A hp hm hc hA

#print axioms original_boson_integrated_diagonal
end
end FCP.BFSSP3AuxHardyG18HBD60BosonScalarInterface
