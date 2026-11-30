import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD5SourceGammaIntertwining

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD5Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD3 FCP.BFSSP3AuxHardyG18HBD5
open scoped BigOperators

private def signedSpatialCoefficient (i : SpaceIndex) (t : ℝ) :
    Matrix SpaceIndex SpaceIndex ℂ :=
  (t : ℂ) • (Matrix.single i (8 : SpaceIndex) (1 : ℂ) - Matrix.single 8 i 1)

open scoped Matrix.Norms.Operator in
set_option maxRecDepth 4096 in
theorem original_paired_gamma_plane_intertwining (i : SpaceIndex)
    (hi : i ≠ 8) (t : ℝ) (k : SpaceIndex) :
    NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) *
        (pairedAlgebraData.gamma k).map Complex.ofReal =
      (∑ l : SpaceIndex, NormedSpace.exp (signedSpatialCoefficient i t) l k •
        (pairedAlgebraData.gamma l).map Complex.ofReal) *
        NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) := by
  change NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) *
      complexSourceGamma pairedAlgebraData k =
    (∑ l : SpaceIndex, NormedSpace.exp ((t : ℂ) • spatialPlaneGenerator i) l k •
      complexSourceGamma pairedAlgebraData l) *
      NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t)
  exact finite_source_gamma_intertwining pairedAlgebraData i hi t k

#print axioms original_paired_gamma_plane_intertwining
end
end FCP.BFSSP3AuxHardyG18HBD5Independent
