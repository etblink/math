import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52Bucket0Imag0

/-! A reusable aligned source-decoding bridge. A frozen block may be
materialized through small source-bound chunks rather than a giant reduction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52

theorem blockRecords_append_aligned (xs ys : List Char)
    (h : xs.length % 6 = 0) :
    blockRecords (xs ++ ys) = blockRecords xs ++ blockRecords ys := by
  match xs with
  | [] => rfl
  | [_] => simp at h
  | [_, _] => simp at h
  | [_, _, _] => simp at h
  | [_, _, _, _] => simp at h
  | [_, _, _, _, _] => simp at h
  | a :: b :: c :: d :: e :: f :: tail =>
    have ht : tail.length % 6 = 0 := by
      simp only [List.length_cons] at h
      omega
    simp only [List.cons_append, blockRecords]
    rw [blockRecords_append_aligned tail ys ht]
termination_by xs.length
decreasing_by
  simp_wf
  omega

#print axioms blockRecords_append_aligned

def decodedGlobal (b : Fin 256) (s : String) : List OccupationRecord :=
  (blockRecords s.toList).map (globalizeRecord b)

theorem decodedGlobal_append (b : Fin 256) (s t : String)
    (h : s.toList.length % 6 = 0) :
    decodedGlobal b (s ++ t) = decodedGlobal b s ++ decodedGlobal b t := by
  unfold decodedGlobal
  rw [String.toList_append, blockRecords_append_aligned _ _ h, List.map_append]

#print axioms decodedGlobal_append

theorem decodedGlobal_source (b : Fin 256) :
    globalBlockRecords b = decodedGlobal b (seedBlocks[b.val]?.getD "") := rfl

#print axioms decodedGlobal_source

end FCP.BFSSFixed52
