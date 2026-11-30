import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD1OriginalScaledCommutator
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD0ConditionalNativeIntertwining

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD1Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD0 FCP.BFSSP3AuxHardyG18HBD1
open scoped BigOperators

attribute [local irreducible] sourceNormalizedGamma planeK

set_option maxRecDepth 4096 in
set_option diagnostics true in
/-- The paired original finite intertwiner with its scaled premise discharged. -/
theorem paired_plane_intertwine (i : SpaceIndex) (t : ℝ) (q : Source48Label) :
    (planeUnitary pairedAlgebraData i t : Op) * sourceNormalizedGamma q =
      (∑ p : Source48Label,
        (NormedSpace.exp (planeCoefficients pairedAlgebraData i t)) p q •
          sourceNormalizedGamma p) * (planeUnitary pairedAlgebraData i t : Op) :=
  plane_intertwine_of_scaled_commutator pairedAlgebraData i t
    (planeCoefficients pairedAlgebraData i t) (scaled_plane_commutator pairedAlgebraData i t) q

#print axioms paired_plane_intertwine
end
end FCP.BFSSP3AuxHardyG18HBD1Independent
