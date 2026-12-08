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

/-- The actual original infinitesimal generator vanishes if its packed action does. -/
theorem original_fixed52_plane_annihilation_of_packed (i : SpaceIndex)
    (h : packedBivectorAction (planeMatrix pairedAlgebraData i) literalPackedSeed = 0) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  have e := packedBivector_intertwine (planeMatrix pairedAlgebraData i) literalPackedSeed
  rw [h, map_zero] at e
  have h0 : planeK pairedAlgebraData i (packedCarrier literalPackedSeed) = 0 := e.symm
  rw [originalFixed52Seed]
  -- Abstract the concrete terms on both sides before rewriting the scalar action.
  clear e h
  revert h0
  generalize hT : planeK pairedAlgebraData i = T
  generalize hv : packedCarrier literalPackedSeed = v
  generalize hr : (1 / Real.sqrt 8072064 : ℝ) = r
  clear hT hv hr
  intro hzero
  rw [← Complex.coe_smul r v]
  rw [map_smul T, hzero, smul_zero]

#print axioms original_fixed52_plane_annihilation_of_packed

end
end FCP.BFSSFixed52Independent
