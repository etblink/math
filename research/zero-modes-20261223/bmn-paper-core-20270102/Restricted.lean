import Bind
namespace FCP.BMNFinite
noncomputable section
open OAI.BFSSQuantum FCP.BMNMassCore
variable (rate_invariant : ∀ (i j : SpaceIndex) {M : AlgebraData 2}
  (G : M.GaugeData), i < j → ∀ f : G.invariantCore, coreRate i j M f.val ∈ G.invariantCore)
variable {M : AlgebraData 2} (G : M.GaugeData)
def angular (i j : SpaceIndex) (h : i < j) : Module.End ℂ G.invariantCore where
  toFun f := Complex.I • (⟨coreRate i j M f.val,rate_invariant i j G h f⟩ : G.invariantCore)
  map_add' f k := by
    apply Subtype.ext
    change Complex.I • coreRate i j M (f.val+k.val) = _
    rw [map_add,smul_add]
    rfl
  map_smul' z f := by
    apply Subtype.ext
    change Complex.I • coreRate i j M (z • f.val) = _
    rw [map_smul,smul_comm]
    rfl

theorem paper_angular (hg : ∀ k, M.gamma k = FCP.BFSSGamma9.gamma k)
    (i j : SpaceIndex) (h : i < j) (f : G.invariantCore) :
    paperJ M i j f.val = (angular rate_invariant G i j h f).val := by
  rw [paper_core M hg i j h]
  rfl
#print axioms paper_angular
end
end FCP.BMNFinite
