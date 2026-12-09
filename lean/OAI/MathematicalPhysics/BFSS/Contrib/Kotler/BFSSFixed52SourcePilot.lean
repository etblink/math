import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52AccumulatorMerge

/-! Source-bound kernel computation pilot. Every expected literal is checked
against the actual frozen decoder or original ordered row action. No full-plane
zero premise is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52

open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A

def pilotSeed : List OccupationRecord :=
  [(0, -84), (38016, -42), (39168, -42), (41600, 21),
    (42048, 21), (49920, 21), (51264, 21)]

theorem pilotSeed_source : globalBlockRecords 0 = pilotSeed := by
  decide +kernel

#print axioms pilotSeed_source

def pilotRealEven : List (ℕ × ℤ) :=
  [(4097, 84), (33921, 42), (35073, 42), (45697, -21),
    (46145, -21), (54017, -21), (55361, -21)]

def pilotRealOdd : List (ℕ × ℤ) :=
  [(4097, -84), (33921, 42), (35073, 42), (45697, 21),
    (46145, 21), (54017, 21), (55361, 21)]

def pilotImagEven : List (ℕ × ℤ) :=
  [(4097, 84), (33921, -42), (35073, -42), (45697, -21),
    (46145, -21), (54017, -21), (55361, -21)]

def pilotImagOdd : List (ℕ × ℤ) :=
  [(4097, -84), (33921, -42), (35073, -42), (45697, 21),
    (46145, 21), (54017, 21), (55361, 21)]

theorem pilotRealEven_compute :
    rowPhaseRecords pilotSeed 7 (0,0) (phaseReal (residualPhase 7 (0,0))) =
      pilotRealEven := by
  decide +kernel

#print axioms pilotRealEven_compute

theorem pilotRealOdd_compute :
    rowPhaseRecords pilotSeed 7 (0,1) (phaseReal (residualPhase 7 (0,1))) =
      pilotRealOdd := by
  decide +kernel

#print axioms pilotRealOdd_compute

theorem pilotImagEven_compute :
    rowPhaseRecords pilotSeed 0 (0,0) (phaseImag (residualPhase 0 (0,0))) =
      pilotImagEven := by
  decide +kernel

#print axioms pilotImagEven_compute

theorem pilotImagOdd_compute :
    rowPhaseRecords pilotSeed 0 (0,1) (phaseImag (residualPhase 0 (0,1))) =
      pilotImagOdd := by
  decide +kernel

#print axioms pilotImagOdd_compute

def pilotPairTree (xs ys : List (ℕ × ℤ)) : SparseAccumulator :=
  SparseAccumulator.merge 24
    (SparseAccumulator.insertMany 24 .empty xs)
    (SparseAccumulator.insertMany 24 .empty ys)

def sourcePairTree (i : SpaceIndex) (phase : ℕ → ℤ) : SparseAccumulator :=
  pilotPairTree
    (rowPhaseRecords (globalBlockRecords 0) i (0,0) (phase (residualPhase i (0,0))))
    (rowPhaseRecords (globalBlockRecords 0) i (0,1) (phase (residualPhase i (0,1))))

private theorem sourcePairTree_eq (i : SpaceIndex) (phase : ℕ → ℤ)
    (xs ys : List (ℕ × ℤ))
    (hx : rowPhaseRecords pilotSeed i (0,0) (phase (residualPhase i (0,0))) = xs)
    (hy : rowPhaseRecords pilotSeed i (0,1) (phase (residualPhase i (0,1))) = ys) :
    sourcePairTree i phase = pilotPairTree xs ys := by
  unfold sourcePairTree
  rw [pilotSeed_source, hx, hy]

theorem pilotReal_tree_source :
    sourcePairTree 7 phaseReal = pilotPairTree pilotRealEven pilotRealOdd :=
  sourcePairTree_eq 7 phaseReal _ _ pilotRealEven_compute pilotRealOdd_compute

#print axioms pilotReal_tree_source

theorem pilotImag_tree_source :
    sourcePairTree 0 phaseImag = pilotPairTree pilotImagEven pilotImagOdd :=
  sourcePairTree_eq 0 phaseImag _ _ pilotImagEven_compute pilotImagOdd_compute

#print axioms pilotImag_tree_source

/-- The actual two-row partial sum must preserve a surviving nonzero coefficient,
not merely pass a zero test at one canceled key. -/
theorem pilotReal_tree_compute :
    SparseAccumulator.get 24 (pilotPairTree pilotRealEven pilotRealOdd) 4097 = 0 ∧
    SparseAccumulator.get 24 (pilotPairTree pilotRealEven pilotRealOdd) 33921 = 84 ∧
    SparseAccumulator.allZero (pilotPairTree pilotRealEven pilotRealOdd) = false := by
  decide +kernel

#print axioms pilotReal_tree_compute

theorem pilotImag_tree_compute :
    SparseAccumulator.get 24 (pilotPairTree pilotImagEven pilotImagOdd) 4097 = 0 ∧
    SparseAccumulator.get 24 (pilotPairTree pilotImagEven pilotImagOdd) 33921 = -84 ∧
    SparseAccumulator.allZero (pilotPairTree pilotImagEven pilotImagOdd) = false := by
  decide +kernel

#print axioms pilotImag_tree_compute

end FCP.BFSSFixed52
