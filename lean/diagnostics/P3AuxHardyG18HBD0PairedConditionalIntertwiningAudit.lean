import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD0ConditionalNativeIntertwining

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD0Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD0
open scoped BigOperators

private def pairedCoefficients (i : SpaceIndex) (t : ℝ) :
    Matrix Source48Label Source48Label ℂ :=
  (t : ℂ) • (planeMatrix pairedAlgebraData i).map Complex.ofReal

attribute [local irreducible] sourceNormalizedGamma planeK

set_option maxRecDepth 4096 in
set_option diagnostics true in
/-- Original paired data and the literal coefficient matrix with an explicit scaled premise. -/
theorem paired_plane_intertwine_of_scaled_commutator (i : SpaceIndex) (t : ℝ)
    (h : ∀ q : Source48Label,
      ((t : ℂ) • planeK pairedAlgebraData i) * sourceNormalizedGamma q -
        sourceNormalizedGamma q * ((t : ℂ) • planeK pairedAlgebraData i) =
        ∑ p : Source48Label, pairedCoefficients i t p q • sourceNormalizedGamma p)
    (q : Source48Label) :
    (planeUnitary pairedAlgebraData i t : Op) * sourceNormalizedGamma q =
      (∑ p : Source48Label, (NormedSpace.exp (pairedCoefficients i t)) p q •
        sourceNormalizedGamma p) * (planeUnitary pairedAlgebraData i t : Op) :=
  plane_intertwine_of_scaled_commutator pairedAlgebraData i t (pairedCoefficients i t) h q

#print axioms paired_plane_intertwine_of_scaled_commutator
end
end FCP.BFSSP3AuxHardyG18HBD0Independent
