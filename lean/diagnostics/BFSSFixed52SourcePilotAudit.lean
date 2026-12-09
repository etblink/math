import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SourcePilot
import diagnostics.BFSSFixed52AccumulatorMergeAudit

/-! Independent original row sum and source-bound partial accumulator checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52

attribute [local irreducible] globalBlockRecords rowPhaseRecords pilotSeed
attribute [local irreducible] pilotRealEven pilotRealOdd pilotImagEven pilotImagOdd

theorem source_pair_original_rows (i : SpaceIndex) (phase : ℕ → ℤ) (m : Occupation) :
    SparseAccumulator.get 24 (sourcePairTree i phase) m.val =
      forwardRecordRow (globalBlockRecords 0) i (0,0) m * phase (residualPhase i (0,0)) +
      forwardRecordRow (globalBlockRecords 0) i (0,1) m * phase (residualPhase i (0,1)) := by
  unfold sourcePairTree pilotPairTree
  rw [SparseAccumulator.get_merge_insertMany 24 _ _ m.val m.isLt
    (rowPhaseRecords_bounded (globalBlockRecords 0) i (0,0) _)
    (rowPhaseRecords_bounded (globalBlockRecords 0) i (0,1) _),
    SparseAccumulator.keyedSum_append, rowPhaseRecords_sum, rowPhaseRecords_sum]

#print axioms source_pair_original_rows

theorem source_real_partial_control :
    SparseAccumulator.get 24 (sourcePairTree 7 phaseReal) 4097 = 0 ∧
    SparseAccumulator.get 24 (sourcePairTree 7 phaseReal) 33921 = 84 ∧
    SparseAccumulator.allZero (sourcePairTree 7 phaseReal) = false := by
  rw [pilotReal_tree_source]
  exact pilotReal_tree_compute

#print axioms source_real_partial_control

theorem source_imag_partial_control :
    SparseAccumulator.get 24 (sourcePairTree 0 phaseImag) 4097 = 0 ∧
    SparseAccumulator.get 24 (sourcePairTree 0 phaseImag) 33921 = -84 ∧
    SparseAccumulator.allZero (sourcePairTree 0 phaseImag) = false := by
  rw [pilotImag_tree_source]
  exact pilotImag_tree_compute

#print axioms source_imag_partial_control

end FCP.BFSSFixed52Independent
