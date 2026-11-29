import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HFinitaryExponentialCovariance

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18H
open scoped BigOperators

/-- Original paired SU(2) data, arbitrary angle, exact Source48 labels.
No supplied finite covariance premise. -/
theorem pairedFiniteMajoranaCovariance (i : SpaceIndex) (t : ℝ)
    (q : Source48Label) :
    (planeUnitary pairedAlgebraData i t : Op) * sourceNormalizedGamma q *
      star (planeUnitary pairedAlgebraData i t : Op) =
      ∑ p : Source48Label, (NormedSpace.exp (planeCoefficients pairedAlgebraData i t)) p q •
        sourceNormalizedGamma p :=
  planeMajorana_conjugation pairedAlgebraData i t q

#print axioms pairedFiniteMajoranaCovariance
end
end FCP.BFSSP3AuxHardyG18HIndependent
