import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SparseAccumulator

/-! Compositional sparse accumulation. Merge is checked against the qualified
pointwise lookup, so independently constructed blocks may be combined exactly. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open scoped BigOperators

namespace SparseAccumulator

def isEmpty : SparseAccumulator → Bool
  | .empty => true
  | _ => false

private theorem eq_empty_of_isEmpty (t : SparseAccumulator) (h : isEmpty t = true) :
    t = .empty := by
  cases t <;> simp_all [isEmpty]

/-- Merge two partial accumulators at the same remaining key depth.
Empty branches are returned directly rather than expanded into dense trees. -/
def merge : ℕ → SparseAccumulator → SparseAccumulator → SparseAccumulator
  | 0, t, u => .tip (t.value + u.value)
  | d + 1, t, u =>
    if isEmpty t then u
    else if isEmpty u then t
    else .fork (merge d t.low u.low) (merge d t.high u.high)

theorem get_merge (d : ℕ) (t u : SparseAccumulator) (m : ℕ) :
    get d (merge d t u) m = get d t m + get d u m := by
  induction d generalizing t u m with
  | zero => rfl
  | succ d ih =>
    by_cases ht : isEmpty t = true
    · have he := eq_empty_of_isEmpty t ht
      subst t
      simp only [merge, isEmpty, if_true, get_empty, zero_add]
    · by_cases hu : isEmpty u = true
      · have he := eq_empty_of_isEmpty u hu
        subst u
        simp only [merge, ite_eq_right ht, isEmpty, if_true, get_empty, add_zero]
      · simp only [merge, ite_eq_right ht, ite_eq_right hu]
        by_cases hm : m < 2 ^ d
        · simp only [get, ite_eq_left hm, low]
          exact ih t.low u.low m
        · simp only [get, ite_eq_right hm, high]
          exact ih t.high u.high (m - 2 ^ d)

#print axioms get_merge

/-- Pointwise equivalence for independently accumulated shards, no tree shape premise. -/
theorem get_merge_insertMany (d : ℕ) (xs ys : List (ℕ × ℤ))
    (m : ℕ) (hm : m < 2 ^ d)
    (hx : ∀ r ∈ xs, r.1 < 2 ^ d) (hy : ∀ r ∈ ys, r.1 < 2 ^ d) :
    get d (merge d (insertMany d .empty xs) (insertMany d .empty ys)) m =
      keyedSum (xs ++ ys) m := by
  rw [get_merge, get_insertMany d .empty xs m hm hx,
    get_insertMany d .empty ys m hm hy, get_empty, zero_add, zero_add, keyedSum_append]

#print axioms get_merge_insertMany

/-- Two successful exact shard computations can be composed pointwise. -/
theorem get_merge_of_sums (d : ℕ) (t u : SparseAccumulator)
    (xs ys : List (ℕ × ℤ))
    (hx : ∀ m : ℕ, m < 2 ^ d → get d t m = keyedSum xs m)
    (hy : ∀ m : ℕ, m < 2 ^ d → get d u m = keyedSum ys m)
    (m : ℕ) (hm : m < 2 ^ d) :
    get d (merge d t u) m = keyedSum (xs ++ ys) m := by
  rw [get_merge, hx m hm, hy m hm, keyedSum_append]

#print axioms get_merge_of_sums

/-- A positive control and two failures, including a collision of different keys. -/
theorem merge_controls :
    allZero (merge 4
      (insertMany 4 .empty [(3, 7), (12, 4)])
      (insertMany 4 .empty [(3, -7), (12, -4)])) = true ∧
    allZero (merge 4
      (insertMany 4 .empty [(3, 7)])
      (insertMany 4 .empty [(3, -6)])) = false ∧
    allZero (merge 4
      (insertMany 4 .empty [(3, 7)])
      (insertMany 4 .empty [(4, -7)])) = false := by
  decide +kernel

#print axioms merge_controls

end SparseAccumulator

theorem blockPhaseRecords_bounded (b : Fin 256) (i : SpaceIndex) (phase : ℕ → ℤ) :
    ∀ r ∈ blockPhaseRecords b i phase, r.1 < 2 ^ 24 := by
  intro r hr
  unfold blockPhaseRecords at hr
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hr
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hj
  exact rowPhaseRecords_bounded (globalBlockRecords b) i (j,e)
    (phase (residualPhase i (j,e))) r he

#print axioms blockPhaseRecords_bounded

def blockPhaseTree (b : Fin 256) (i : SpaceIndex) (phase : ℕ → ℤ) : SparseAccumulator :=
  SparseAccumulator.insertMany 24 .empty (blockPhaseRecords b i phase)

theorem blockPhaseTree_sum (b : Fin 256) (i : SpaceIndex) (phase : ℕ → ℤ)
    (m : Occupation) :
    SparseAccumulator.get 24 (blockPhaseTree b i phase) m.val =
      SparseAccumulator.keyedSum (blockPhaseRecords b i phase) m.val := by
  unfold blockPhaseTree
  rw [SparseAccumulator.get_insertMany 24 .empty _ m.val m.isLt
    (blockPhaseRecords_bounded b i phase), SparseAccumulator.get_empty, zero_add]

#print axioms blockPhaseTree_sum

/-- Reference composition of block trees. Independent shard producers can use
get_merge_of_sums without depending on this particular association order. -/
def blockForest (i : SpaceIndex) (phase : ℕ → ℤ) : List (Fin 256) → SparseAccumulator
  | [] => .empty
  | b :: bs => SparseAccumulator.merge 24 (blockPhaseTree b i phase) (blockForest i phase bs)

theorem blockForest_sum (i : SpaceIndex) (phase : ℕ → ℤ) (bs : List (Fin 256))
    (m : Occupation) :
    SparseAccumulator.get 24 (blockForest i phase bs) m.val =
      SparseAccumulator.keyedSum (bs.flatMap fun b => blockPhaseRecords b i phase) m.val := by
  induction bs with
  | nil =>
    change SparseAccumulator.get 24 .empty m.val = 0
    exact SparseAccumulator.get_empty 24 m.val
  | cons b bs ih =>
    change SparseAccumulator.get 24
        (SparseAccumulator.merge 24 (blockPhaseTree b i phase) (blockForest i phase bs)) m.val =
      SparseAccumulator.keyedSum
        (blockPhaseRecords b i phase ++ bs.flatMap (fun b => blockPhaseRecords b i phase)) m.val
    rw [SparseAccumulator.get_merge, blockPhaseTree_sum b i phase m, ih,
      SparseAccumulator.keyedSum_append]

#print axioms blockForest_sum

theorem blockForest_append_sum (i : SpaceIndex) (phase : ℕ → ℤ)
    (xs ys : List (Fin 256)) (m : Occupation) :
    SparseAccumulator.get 24
      (SparseAccumulator.merge 24 (blockForest i phase xs) (blockForest i phase ys)) m.val =
      SparseAccumulator.get 24 (blockForest i phase (xs ++ ys)) m.val := by
  rw [SparseAccumulator.get_merge, blockForest_sum i phase xs m,
    blockForest_sum i phase ys m, blockForest_sum i phase (xs ++ ys) m]
  rw [List.flatMap_append, SparseAccumulator.keyedSum_append]

#print axioms blockForest_append_sum

def mergedPlaneZero (i : SpaceIndex) (phase : ℕ → ℤ) : Bool :=
  SparseAccumulator.allZero (blockForest i phase (List.finRange 256))

theorem mergedPlaneZero_sound (i : SpaceIndex) (phase : ℕ → ℤ)
    (h : mergedPlaneZero i phase = true) (m : Occupation) :
    (∑ b : Fin 256, ∑ p : Source48Label,
      forwardRecordRow (globalBlockRecords b) i p m * phase (residualPhase i p)) = 0 := by
  have hz : SparseAccumulator.get 24 (blockForest i phase (List.finRange 256)) m.val = 0 :=
    SparseAccumulator.allZero_sound _ h 24 m.val
  rw [blockForest_sum] at hz
  change SparseAccumulator.keyedSum (planePhaseRecords i phase) m.val = 0 at hz
  exact (planePhaseRecords_sum i phase m).symm.trans hz

#print axioms mergedPlaneZero_sound

end FCP.BFSSFixed52
