import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52OutputBucket
import diagnostics.BFSSFixed52SourcePilotAudit

/-! Independent transfer from exhaustive output-bucket cancellation to
the original normalized BFSS seed, with source-bound bucket controls. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G
open scoped BigOperators

attribute [local irreducible] pairedAlgebraData planeOutputSupport
attribute [local irreducible] blockCheck bucketPhaseZero

theorem original_fixed52_bucket_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (hcheck : ∀ b : Fin 256, blockCheck b.val = true)
    (hreal : ∀ b : Fin 256, bucketPhaseZero b i phaseReal = true)
    (himag : ∀ b : Fin 256, bucketPhaseZero b i phaseImag = true) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  have hbound (c : Fin 256) :
      ∀ s ∈ blockRecords (seedBlocks[c.val]?.getD "").toList, s.1 < 65536 :=
    (blockCheck_sound c.val (hcheck c)).2
  apply original_fixed52_forward_annihilation i hi hcheck
  intro m _
  let b := occupationBlock m
  exact ⟨bucketPhaseZero_sound b i phaseReal (hreal b) m rfl hbound,
    bucketPhaseZero_sound b i phaseImag (himag b) m rfl hbound⟩

#print axioms original_fixed52_bucket_annihilation

/-- Independent transfer through the new evaluator. The concrete bucket
certificates are deliberately left as explicit obligations. -/
theorem original_fixed52_sorted_bucket_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (hcheck : ∀ b : Fin 256, blockCheck b.val = true)
    (hreal : ∀ b : Fin 256, bucketSortedZero b i phaseReal = true)
    (himag : ∀ b : Fin 256, bucketSortedZero b i phaseImag = true) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  have hbound (c : Fin 256) :
      ∀ s ∈ blockRecords (seedBlocks[c.val]?.getD "").toList, s.1 < 65536 :=
    (blockCheck_sound c.val (hcheck c)).2
  apply original_fixed52_forward_annihilation i hi hcheck
  intro m _
  let b := occupationBlock m
  exact ⟨bucketSortedZero_sound b i phaseReal (hreal b) m rfl hbound,
    bucketSortedZero_sound b i phaseImag (himag b) m rfl hbound⟩

#print axioms original_fixed52_sorted_bucket_annihilation

end
end FCP.BFSSFixed52Independent
