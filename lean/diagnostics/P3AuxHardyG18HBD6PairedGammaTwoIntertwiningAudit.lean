import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD6SourceGammaTwoIntertwining

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD6Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD3 FCP.BFSSP3AuxHardyG18HBD5
open FCP.BFSSP3AuxHardyG18HBD6
open scoped BigOperators Matrix.Norms.Operator

private def pairedGammaColumn (i : SpaceIndex) (t : ℝ) (k : SpaceIndex) :
    Matrix SpinIndex SpinIndex ℂ :=
  ∑ l : SpaceIndex, NormedSpace.exp ((t : ℂ) • spatialPlaneGenerator i) l k •
    (pairedAlgebraData.gamma l).map Complex.ofReal

set_option maxRecDepth 4096 in
theorem original_paired_gammaTwo_plane_intertwining (i : SpaceIndex)
    (hi : i ≠ 8) (t : ℝ) (k j : SpaceIndex) :
    NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) *
        (pairedAlgebraData.gammaTwo k j).map Complex.ofReal =
      ((↑(1 / 2 : ℝ) : ℂ) • (pairedGammaColumn i t k * pairedGammaColumn i t j -
        pairedGammaColumn i t j * pairedGammaColumn i t k)) *
        NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) := by
  change NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) *
      (pairedAlgebraData.gammaTwo k j).map Complex.ofReal =
    ((↑(1 / 2 : ℝ) : ℂ) •
      (rotatedGammaColumn pairedAlgebraData i t k * rotatedGammaColumn pairedAlgebraData i t j -
        rotatedGammaColumn pairedAlgebraData i t j * rotatedGammaColumn pairedAlgebraData i t k)) *
      NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t)
  exact finite_source_gammaTwo_intertwining pairedAlgebraData i hi t k j

#print axioms original_paired_gammaTwo_plane_intertwining
end
end FCP.BFSSP3AuxHardyG18HBD6Independent
