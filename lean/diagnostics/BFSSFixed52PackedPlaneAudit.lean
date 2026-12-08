import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PackedPlane
import diagnostics.BFSSFixed52PackedSeedAudit

/-! Apply the exact packed operator bridge to the frozen normalized original seed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A
open FCP.BFSSMSYPackedCarrier FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3M4LB1SOriginalSource48SkewMatrixFockBivector

attribute [local irreducible] pairedAlgebraData packedBivectorAction literalPackedSeed

/-- Work at symbolic dimension using the actual EuclideanSpace scalar instances.
This avoids comparing a generic restricted scalar action with the concrete PiLp action
after specializing to the original exponentially large carrier. -/
private theorem euclidean_map_real_smul_zero (n : ℕ)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) (r : ℝ) (h : T v = 0) :
    T (r • v) = 0 := by
  rw [← Complex.coe_smul r v, map_smul, h, smul_zero]

/-- The actual original infinitesimal generator vanishes if its packed action does. -/
theorem original_fixed52_plane_annihilation_of_packed (i : SpaceIndex)
    (h : packedBivectorAction (planeMatrix pairedAlgebraData i) literalPackedSeed = 0) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  have e := packedBivector_intertwine (planeMatrix pairedAlgebraData i) literalPackedSeed
  rw [h, map_zero] at e
  have h0 : planeK pairedAlgebraData i (packedCarrier literalPackedSeed) = 0 := e.symm
  rw [originalFixed52Seed]
  exact euclidean_map_real_smul_zero (2 ^ (8 * colorDim 2))
    (planeK pairedAlgebraData i) (packedCarrier literalPackedSeed)
    (1 / Real.sqrt 8072064) h0

#print axioms original_fixed52_plane_annihilation_of_packed

end
end FCP.BFSSFixed52Independent
