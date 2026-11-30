import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD5SourceGammaIntertwining

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD5Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD3 FCP.BFSSP3AuxHardyG18HBD5
open scoped BigOperators

theorem original_paired_gamma_plane_intertwining (i : SpaceIndex)
    (hi : i ≠ 8) (t : ℝ) (k : SpaceIndex) :
    NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) *
        (pairedAlgebraData.gamma k).map Complex.ofReal =
      (∑ l : SpaceIndex, NormedSpace.exp
          ((t : ℂ) • (Matrix.single i 8 (1 : ℂ) - Matrix.single 8 i 1)) l k •
        (pairedAlgebraData.gamma l).map Complex.ofReal) *
        NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) :=
  finite_source_gamma_intertwining pairedAlgebraData i hi t k

#print axioms original_paired_gamma_plane_intertwining
end
end FCP.BFSSP3AuxHardyG18HBD5Independent
