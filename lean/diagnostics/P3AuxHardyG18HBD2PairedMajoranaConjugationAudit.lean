import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD2OriginalMajoranaConjugation

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD2Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD1 FCP.BFSSP3AuxHardyG18HBD2
open scoped BigOperators

attribute [local irreducible] sourceNormalizedGamma planeK

set_option maxRecDepth 4096 in
set_option diagnostics true in
theorem paired_plane_majorana_conjugation (i : SpaceIndex)
    (t : ℝ) (q : Source48Label) :
    (planeUnitary pairedAlgebraData i t : Op) * sourceNormalizedGamma q *
      star (planeUnitary pairedAlgebraData i t : Op) =
      ∑ p : Source48Label,
        (NormedSpace.exp (planeCoefficients pairedAlgebraData i t)) p q • sourceNormalizedGamma p :=
  plane_majorana_conjugation pairedAlgebraData i t q

#print axioms paired_plane_majorana_conjugation
end
end FCP.BFSSP3AuxHardyG18HBD2Independent
