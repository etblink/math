import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52IntegerGather
import diagnostics.BFSSFixed52SparsePlaneAudit

/-! The literal original seed generator vanishes if all exact residual coordinates vanish. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSS1V0
open FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedCarrier FCP.BFSSP3AuxHardyG18G
open scoped BigOperators

attribute [local irreducible] pairedAlgebraData packedBivectorAction packedMajorana starPartner starRowSign
attribute [local irreducible] packedStarResidual packedPairInteger

theorem original_fixed52_integer_residual_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (h : ∀ m : Fin (2 ^ 24),
      packedStarResidual (fun a => seedCoefficient a.val) i m = 0) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  apply original_fixed52_sparse_plane_annihilation i hi
  have hs : literalPackedSeed = integerPacked (fun a => seedCoefficient a.val) := rfl
  rw [hs]
  apply (WithLp.linearEquiv 2 ℂ (Fin (2 ^ 24) → ℂ)).injective
  funext m
  change (∑ p : Source48Label, (((starRowSign i p : ℝ) / 8 : ℝ) : ℂ) •
    packedMajorana p (packedMajorana (starPartner i p)
      (integerPacked (fun a => seedCoefficient a.val)))) m = 0
  rw [packed_sparse_residual_at, h m, mul_zero]

#print axioms original_fixed52_integer_residual_annihilation

end
end FCP.BFSSFixed52Independent
