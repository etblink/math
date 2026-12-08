import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ForwardRecords
import diagnostics.BFSSFixed52BlockCheckAudit

/-! Transfer forward sparse integer cancellation to the original normalized seed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G

attribute [local irreducible] pairedAlgebraData planeOutputSupport residualReal residualImag
attribute [local irreducible] recordSeed blockCheck orderedBlock globalRecordSeed forwardReal forwardImag

theorem original_fixed52_forward_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (hcheck : ∀ b : Fin 256, blockCheck b.val = true)
    (h : ∀ m : Fin (2 ^ 24), m.val ∈ planeOutputSupport i →
      forwardReal i m = 0 ∧ forwardImag i m = 0) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  have hb (b : Fin 256) :
      ∀ r ∈ blockRecords (seedBlocks[b.val]?.getD "").toList, r.1 < 65536 :=
    (blockCheck_sound b.val (hcheck b)).2
  have hf : globalRecordSeed = recordSeed := by
    funext m
    exact globalRecordSeed_eq_recordSeed m hb
  apply original_fixed52_checked_blocks_annihilation i hi hcheck
  intro m hm
  rw [← hf, residualReal_eq_forwardReal, residualImag_eq_forwardImag]
  exact h m hm

#print axioms original_fixed52_forward_annihilation

end
end FCP.BFSSFixed52Independent
