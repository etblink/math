import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SparsePlane
import diagnostics.BFSSFixed52PackedPlaneAudit

/-! Consume the exact sparse row contraction on the literal frozen seed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSS1V0
open FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedCarrier FCP.BFSSP3AuxHardyG18G
open scoped BigOperators

attribute [local irreducible] pairedAlgebraData literalPackedSeed packedBivectorAction
attribute [local irreducible] packedMajorana starPartner starRowSign

/-- A zero sparse sum on the original labels annihilates the actual normalized seed. -/
theorem original_fixed52_sparse_plane_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (h : (∑ p : Source48Label, (((starRowSign i p : ℝ) / 8 : ℝ) : ℂ) •
      packedMajorana p (packedMajorana (starPartner i p) literalPackedSeed)) = 0) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  apply original_fixed52_plane_annihilation_of_packed i
  rw [packed_star_plane_sparse i hi]
  exact h

#print axioms original_fixed52_sparse_plane_annihilation

end
end FCP.BFSSFixed52Independent
