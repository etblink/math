import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD7RealPlaneRotations

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD7Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD3 FCP.BFSSP3AuxHardyG18HBD5
open FCP.BFSSP3AuxHardyG18HBD7
open scoped Matrix.Norms.Operator

private def orbitalRotation (i : SpaceIndex) (t : ℝ) : Matrix SpaceIndex SpaceIndex ℝ :=
  NormedSpace.exp (t • (Matrix.single i (8 : SpaceIndex) (1 : ℝ) - Matrix.single 8 i 1))

private def pairedSpinRotation (i : SpaceIndex) (t : ℝ) : GammaMatrix :=
  NormedSpace.exp (t • pairedAlgebraData.sourceSpinPlaneGenerator i 8)

theorem original_spatial_rotation (i : SpaceIndex) (t : ℝ) :
    (orbitalRotation i t).map Complex.ofReal = NormedSpace.exp ((t : ℂ) • spatialPlaneGenerator i) ∧
      (orbitalRotation i t).transpose * orbitalRotation i t = 1 ∧
      orbitalRotation i t * (orbitalRotation i t).transpose = 1 :=
  ⟨realSpatialPlaneRotation_map i t, realSpatialPlaneRotation_orthogonal i t⟩

theorem original_paired_spin_rotation (i : SpaceIndex) (t : ℝ) :
    (pairedSpinRotation i t).map Complex.ofReal =
        NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) ∧
      (pairedSpinRotation i t).transpose * pairedSpinRotation i t = 1 ∧
      pairedSpinRotation i t * (pairedSpinRotation i t).transpose = 1 :=
  ⟨realSpinPlaneRotation_map pairedAlgebraData i t, realSpinPlaneRotation_orthogonal pairedAlgebraData i t⟩

#print axioms original_spatial_rotation
#print axioms original_paired_spin_rotation
end
end FCP.BFSSP3AuxHardyG18HBD7Independent
