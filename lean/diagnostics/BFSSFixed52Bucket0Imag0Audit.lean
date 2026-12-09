import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52Bucket0Imag0
import diagnostics.BFSSFixed52Bucket0Real7Audit

/-! Independent second complete bucket check and phase-reduced original
seed annihilation consumer. No inactive-channel bucket computations needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G
open scoped BigOperators

theorem literal_bucket0_imag0_zero :
    SparseAccumulator.sortedZero Bucket0Imag0.literalRows = true := by
  decide +kernel

#print axioms literal_bucket0_imag0_zero

theorem source_bucket0_imag0_zero : bucketSortedZero 0 0 phaseImag = true := by
  unfold bucketSortedZero
  rw [Bucket0Imag0.bucket0Imag0_source]
  exact literal_bucket0_imag0_zero

#print axioms source_bucket0_imag0_zero

attribute [local irreducible] pairedAlgebraData blockCheck bucketSortedZero
attribute [local irreducible] planeOutputSupport forwardReal forwardImag

theorem source_bucket0_imag0 (m : Occupation) (hm : occupationBlock m = 0)
    (hcheck : ∀ b : Fin 256, blockCheck b.val = true) :
    forwardImag 0 m = 0 := by
  unfold forwardImag
  exact bucketSortedZero_sound 0 0 phaseImag source_bucket0_imag0_zero m hm
    (fun c => (blockCheck_sound c.val (hcheck c)).2)

#print axioms source_bucket0_imag0

theorem original_fixed52_active_bucket_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (hcheck : ∀ b : Fin 256, blockCheck b.val = true)
    (hactive : ∀ b : Fin 256, bucketSortedZero b i (activePhase i) = true) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  have hbound (c : Fin 256) :
      ∀ s ∈ blockRecords (seedBlocks[c.val]?.getD "").toList, s.1 < 65536 :=
    (blockCheck_sound c.val (hcheck c)).2
  apply original_fixed52_forward_annihilation i hi hcheck
  intro m _
  have ha := bucketSortedZero_sound (occupationBlock m) i (activePhase i)
    (hactive (occupationBlock m)) m rfl hbound
  have hn := inactivePhase_forward_zero i m
  unfold forwardReal forwardImag
  by_cases h : imagPlane i = true
  · simp only [activePhase, ite_eq_left h] at ha
    simp only [inactivePhase, ite_eq_left h] at hn
    exact ⟨hn, ha⟩
  · simp only [activePhase, ite_eq_right h] at ha
    simp only [inactivePhase, ite_eq_right h] at hn
    exact ⟨ha, hn⟩

#print axioms original_fixed52_active_bucket_annihilation

end
end FCP.BFSSFixed52Independent
