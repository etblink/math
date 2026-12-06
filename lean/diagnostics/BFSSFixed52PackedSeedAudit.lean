import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PackedSeed
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPackedCarrier

/-! Read the decoded frozen occupation seed in the original Fock carrier. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedCarrier

def literalPackedSeed : PackedCoordinates :=
  WithLp.toLp 2 fun m : Fin (2 ^ 24) => (seedCoefficient m.val : ℂ)

def originalFixed52Seed : Fermion 2 :=
  (1 / Real.sqrt 8072064 : ℝ) • packedCarrier literalPackedSeed

theorem original_fixed52_seed_ne_zero : originalFixed52Seed ≠ 0 := by
  let m : Fin (2 ^ 24) := ⟨41600, by decide⟩
  have hm : literalPackedSeed m = (21 : ℂ) := by
    change (seedCoefficient 41600 : ℂ) = 21
    rw [fixedSeed_occupationAnchor]
    norm_num
  have hp : literalPackedSeed ≠ 0 := by
    intro h
    have hz := congrArg (fun c : PackedCoordinates => c m) h
    change literalPackedSeed m = 0 at hz
    rw [hm] at hz
    exact (by norm_num : (21 : ℂ) ≠ 0) hz
  have hcarrier : packedCarrier literalPackedSeed ≠ 0 := by
    intro h
    apply hp
    apply packedCarrier.injective
    rw [h, map_zero]
  exact smul_ne_zero (ne_of_gt (by positivity : (0 : ℝ) < 1 / Real.sqrt 8072064)) hcarrier

#print axioms original_fixed52_seed_ne_zero
end
end FCP.BFSSFixed52Independent
