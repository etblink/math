import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange

/-! A compact evaluator for the exact original ordered row. The only new
arithmetic is a structurally recursive bit count. All row parameters are
checked against the frozen source before using the evaluator. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSMSYPackedMask
open scoped BigOperators

def recursivePopcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, m => recursivePopcount d m + (if m.testBit d then 1 else 0)

theorem recursivePopcount_eq (d m : ℕ) :
    recursivePopcount d m = popcountWidth d m := by
  have hs (n : ℕ) : popcountWidth n m =
      ∑ k : Fin n, if m.testBit k.val = true then 1 else 0 := by
    unfold popcountWidth decodeNat
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hs]
  induction d with
  | zero => simp [recursivePopcount]
  | succ d ih =>
    rw [recursivePopcount, Fin.sum_univ_castSucc]
    simpa only [Fin.val_castSucc, Fin.val_last, ih]

#print axioms recursivePopcount_eq

def compactSign (m : Occupation) (j : ℕ) : ℤ :=
  (-1) ^ recursivePopcount 24 (m.val &&& (2 ^ j - 1))

theorem compactSign_eq (m : Occupation) (j : ℕ) :
    compactSign m j = packedIntegerSign m j := by
  unfold compactSign packedIntegerSign
  rw [recursivePopcount_eq]

#print axioms compactSign_eq

/-- Keep the 48 ordered rows, but eliminate repeated partner and phase
evaluation inside each record. -/
def compactRow (rs : List OccupationRecord) (p q : Source48Label) (w : ℤ) :
    List (ℕ × ℤ) :=
  rs.map fun r =>
    let mid := xorMask r.1 q.1
    ((xorMask mid p.1).val, r.2 * w *
      compactSign r.1 (q.1.val + q.2.val) *
      compactSign mid (p.1.val + p.2.val))

theorem compactRow_eq (rs : List OccupationRecord) (i : SpaceIndex)
    (p : Source48Label) (w : ℤ) :
    rowPhaseRecords rs i p w =
      compactRow rs p (arithmeticPartner i p) (arithmeticRowSign i p * w) := by
  unfold rowPhaseRecords compactRow
  apply congrArg (fun f : OccupationRecord → ℕ × ℤ => rs.map f)
  funext r
  simp only [rowDestination, rowForwardWeight, compactSign_eq]
  congr 1
  ring

#print axioms compactRow_eq

theorem compact_pilot_controls :
    compactRow pilotSeed (0,0) (12,0) (-1) = pilotRealEven ∧
    compactRow pilotSeed (0,1) (12,1) 1 = pilotRealOdd := by
  decide +kernel

#print axioms compact_pilot_controls

end FCP.BFSSFixed52
