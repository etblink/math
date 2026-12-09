import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ForwardRecords
import Mathlib.Algebra.BigOperators.Fin

/-! Exact sparse integer accumulation at bounded occupation keys.
No hash collisions, sorting premise, or external evaluator is used in the proof. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open scoped BigOperators

inductive SparseAccumulator where
  | empty
  | tip (value : ℤ)
  | fork (lo hi : SparseAccumulator)
  deriving Inhabited

namespace SparseAccumulator

def low : SparseAccumulator → SparseAccumulator
  | .fork l _ => l
  | _ => .empty

def high : SparseAccumulator → SparseAccumulator
  | .fork _ r => r
  | _ => .empty

def value : SparseAccumulator → ℤ
  | .tip z => z
  | _ => 0

/-- Lookup consumes one high bit per level. -/
def get : ℕ → SparseAccumulator → ℕ → ℤ
  | 0, t, _ => t.value
  | d + 1, t, k =>
    if k < 2 ^ d then get d t.low k else get d t.high (k - 2 ^ d)

/-- Add the signed contribution, retaining all other coefficients. -/
def add : ℕ → SparseAccumulator → ℕ → ℤ → SparseAccumulator
  | 0, t, _, z => .tip (t.value + z)
  | d + 1, t, k, z =>
    if k < 2 ^ d then .fork (add d t.low k z) t.high
    else .fork t.low (add d t.high (k - 2 ^ d) z)

theorem get_empty (d m : ℕ) : get d .empty m = 0 := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    by_cases h : m < 2 ^ d
    · simp only [get, ite_eq_left h, low, ih]
    · simp only [get, ite_eq_right h, high, ih]

#print axioms get_empty

/-- Exact coefficient law, valid for every tree and every bounded key pair. -/
theorem get_add (d : ℕ) (t : SparseAccumulator) (k m : ℕ) (z : ℤ)
    (hk : k < 2 ^ d) (hm : m < 2 ^ d) :
    get d (add d t k z) m = get d t m + (if k = m then z else 0) := by
  induction d generalizing t k m with
  | zero =>
    have he : k = m := by
      simp only [pow_zero] at hk hm
      omega
    simp only [get, add, value, ite_eq_left he]
  | succ d ih =>
    simp only [pow_succ] at hk hm
    by_cases hkl : k < 2 ^ d
    · by_cases hml : m < 2 ^ d
      · simp only [add, get, ite_eq_left hkl, ite_eq_left hml, low]
        exact ih t.low k m hkl hml
      · have hn : k ≠ m := by omega
        simp only [add, get, ite_eq_left hkl, ite_eq_right hml, high,
          ite_eq_right hn, add_zero]
    · by_cases hml : m < 2 ^ d
      · have hn : k ≠ m := by omega
        simp only [add, get, ite_eq_right hkl, ite_eq_left hml, low,
          ite_eq_right hn, add_zero]
      · have hk' : k - 2 ^ d < 2 ^ d := by omega
        have hm' : m - 2 ^ d < 2 ^ d := by omega
        simp only [add, get, ite_eq_right hkl, ite_eq_right hml, high]
        change get d (add d t.high (k - 2 ^ d) z) (m - 2 ^ d) =
          get d t.high (m - 2 ^ d) + (if k = m then z else 0)
        calc
          _ = get d t.high (m - 2 ^ d) +
              (if k - 2 ^ d = m - 2 ^ d then z else 0) :=
            ih t.high (k - 2 ^ d) (m - 2 ^ d) hk' hm'
          _ = _ := by
            by_cases he : k = m
            · have he' : k - 2 ^ d = m - 2 ^ d := by omega
              simp only [ite_eq_left he, ite_eq_left he']
            · have hn : k - 2 ^ d ≠ m - 2 ^ d := by omega
              simp only [ite_eq_right hn, ite_eq_right he]

#print axioms get_add

def keyedSum (rs : List (ℕ × ℤ)) (m : ℕ) : ℤ :=
  (rs.map fun r => if r.1 = m then r.2 else 0).sum

def insertMany (d : ℕ) (t : SparseAccumulator) : List (ℕ × ℤ) → SparseAccumulator
  | [] => t
  | r :: rs => insertMany d (add d t r.1 r.2) rs

theorem get_insertMany (d : ℕ) (t : SparseAccumulator) (rs : List (ℕ × ℤ))
    (m : ℕ) (hm : m < 2 ^ d) (hbound : ∀ r ∈ rs, r.1 < 2 ^ d) :
    get d (insertMany d t rs) m = get d t m + keyedSum rs m := by
  induction rs generalizing t with
  | nil => simp [insertMany, keyedSum]
  | cons r rs ih =>
    have hr := hbound r (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ s ∈ rs, s.1 < 2 ^ d := fun s hs =>
      hbound s (List.mem_cons.mpr (Or.inr hs))
    change get d (insertMany d (add d t r.1 r.2) rs) m =
      get d t m + ((if r.1 = m then r.2 else 0) + keyedSum rs m)
    rw [ih (add d t r.1 r.2) ht, get_add d t r.1 m r.2 hr hm, add_assoc]

#print axioms get_insertMany

/-- Structural zero test, including empty branches without traversing the full carrier. -/
def allZero : SparseAccumulator → Bool
  | .empty => true
  | .tip z => decide (z = 0)
  | .fork l r => allZero l && allZero r

theorem allZero_sound (t : SparseAccumulator) (h : allZero t = true)
    (d m : ℕ) : get d t m = 0 := by
  induction t generalizing d m with
  | empty => exact get_empty d m
  | tip z =>
    have hz : z = 0 := of_decide_eq_true h
    cases d with
    | zero => exact hz
    | succ d =>
      by_cases hm : m < 2 ^ d
      · simp only [get, ite_eq_left hm, low, get_empty]
      · simp only [get, ite_eq_right hm, high, get_empty]
  | fork l r il ir =>
    have hh : allZero l = true ∧ allZero r = true := Bool.and_eq_true_iff.mp h
    cases d with
    | zero => rfl
    | succ d =>
      by_cases hm : m < 2 ^ d
      · simp only [get, ite_eq_left hm, low]
        exact il hh.1 d m
      · simp only [get, ite_eq_right hm, high]
        exact ir hh.2 d (m - 2 ^ d)

#print axioms allZero_sound

theorem zero_certificate (d : ℕ) (rs : List (ℕ × ℤ))
    (hbound : ∀ r ∈ rs, r.1 < 2 ^ d)
    (hzero : allZero (insertMany d .empty rs) = true)
    (m : ℕ) (hm : m < 2 ^ d) : keyedSum rs m = 0 := by
  have h := get_insertMany d .empty rs m hm hbound
  rw [get_empty, zero_add, allZero_sound _ hzero d m] at h
  exact h.symm

#print axioms zero_certificate

/-- Controls include equal-and-opposite terms, a nonzero sum and wrong-key cancellation. -/
theorem sparseAccumulator_controls :
    allZero (insertMany 4 .empty [(3, 7), (12, 4), (3, -7), (12, -4)]) = true ∧
    allZero (insertMany 4 .empty [(3, 7), (3, -6)]) = false ∧
    allZero (insertMany 4 .empty [(3, 7), (4, -7)]) = false := by
  decide +kernel

#print axioms sparseAccumulator_controls

theorem keyedSum_append (xs ys : List (ℕ × ℤ)) (m : ℕ) :
    keyedSum (xs ++ ys) m = keyedSum xs m + keyedSum ys m := by
  simp only [keyedSum, List.map_append, List.sum_append]

#print axioms keyedSum_append

theorem keyedSum_flatMap {α : Type} (xs : List α)
    (f : α → List (ℕ × ℤ)) (m : ℕ) :
    keyedSum (xs.flatMap f) m = (xs.map fun x => keyedSum (f x) m).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change keyedSum (f x ++ xs.flatMap f) m =
      keyedSum (f x) m + (xs.map fun x => keyedSum (f x) m).sum
    rw [keyedSum_append, ih]

#print axioms keyedSum_flatMap

end SparseAccumulator

/-- Emit one keyed phase-weighted contribution for every original record. -/
def rowPhaseRecords (rs : List OccupationRecord) (i : SpaceIndex)
    (p : Source48Label) (w : ℤ) : List (ℕ × ℤ) :=
  rs.map fun r => ((rowDestination i p r.1).val, r.2 * rowForwardWeight i p r.1 * w)

theorem rowPhaseRecords_bounded (rs : List OccupationRecord) (i : SpaceIndex)
    (p : Source48Label) (w : ℤ) :
    ∀ r ∈ rowPhaseRecords rs i p w, r.1 < 2 ^ 24 := by
  intro r hr
  obtain ⟨s, _, hs⟩ := List.mem_map.mp hr
  rw [← hs]
  exact (rowDestination i p s.1).isLt

#print axioms rowPhaseRecords_bounded

theorem rowPhaseRecords_sum (rs : List OccupationRecord) (i : SpaceIndex)
    (p : Source48Label) (w : ℤ) (m : Occupation) :
    SparseAccumulator.keyedSum (rowPhaseRecords rs i p w) m.val =
      forwardRecordRow rs i p m * w := by
  induction rs with
  | nil => simp [SparseAccumulator.keyedSum, rowPhaseRecords, forwardRecordRow]
  | cons r rs ih =>
    change (if (rowDestination i p r.1).val = m.val then
      r.2 * rowForwardWeight i p r.1 * w else 0) +
      SparseAccumulator.keyedSum (rowPhaseRecords rs i p w) m.val =
        (forwardRecordContribution i p m r + forwardRecordRow rs i p m) * w
    rw [ih]
    unfold forwardRecordContribution
    by_cases h : rowDestination i p r.1 = m
    · have hv : (rowDestination i p r.1).val = m.val := congrArg Fin.val h
      rw [ite_eq_left hv, ite_eq_left h]
      ring
    · have hv : (rowDestination i p r.1).val ≠ m.val := fun he => h (Fin.ext he)
      simp only [ite_eq_right hv, ite_eq_right h, zero_add]

#print axioms rowPhaseRecords_sum

theorem rowPhaseRecords_zero_transfer (rs : List OccupationRecord) (i : SpaceIndex)
    (p : Source48Label) (w : ℤ)
    (h : SparseAccumulator.allZero
      (SparseAccumulator.insertMany 24 .empty (rowPhaseRecords rs i p w)) = true)
    (m : Occupation) : forwardRecordRow rs i p m * w = 0 := by
  rw [← rowPhaseRecords_sum]
  exact SparseAccumulator.zero_certificate 24 _ (rowPhaseRecords_bounded rs i p w) h m.val m.isLt

#print axioms rowPhaseRecords_zero_transfer

/-- Enumerate the actual 48 row labels without a noncomputable ordering. -/
def blockPhaseRecords (b : Fin 256) (i : SpaceIndex) (phase : ℕ → ℤ) :
    List (ℕ × ℤ) :=
  (List.finRange 24).flatMap fun j =>
    (List.finRange 2).flatMap fun e =>
      rowPhaseRecords (globalBlockRecords b) i (j,e) (phase (residualPhase i (j,e)))

def planePhaseRecords (i : SpaceIndex) (phase : ℕ → ℤ) : List (ℕ × ℤ) :=
  (List.finRange 256).flatMap fun b => blockPhaseRecords b i phase

theorem planePhaseRecords_bounded (i : SpaceIndex) (phase : ℕ → ℤ) :
    ∀ r ∈ planePhaseRecords i phase, r.1 < 2 ^ 24 := by
  intro r hr
  unfold planePhaseRecords blockPhaseRecords at hr
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hr
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hb
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hj
  exact rowPhaseRecords_bounded (globalBlockRecords b) i (j,e)
    (phase (residualPhase i (j,e))) r he

#print axioms planePhaseRecords_bounded

theorem planePhaseRecords_sum (i : SpaceIndex) (phase : ℕ → ℤ) (m : Occupation) :
    SparseAccumulator.keyedSum (planePhaseRecords i phase) m.val =
      ∑ b : Fin 256, ∑ p : Source48Label,
        forwardRecordRow (globalBlockRecords b) i p m * phase (residualPhase i p) := by
  unfold planePhaseRecords
  rw [SparseAccumulator.keyedSum_flatMap, ← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro b _
  unfold blockPhaseRecords
  rw [SparseAccumulator.keyedSum_flatMap, ← Fin.sum_univ_def, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [SparseAccumulator.keyedSum_flatMap, ← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro e _
  exact rowPhaseRecords_sum (globalBlockRecords b) i (j,e)
    (phase (residualPhase i (j,e))) m

#print axioms planePhaseRecords_sum

def planePhaseZero (i : SpaceIndex) (phase : ℕ → ℤ) : Bool :=
  SparseAccumulator.allZero
    (SparseAccumulator.insertMany 24 .empty (planePhaseRecords i phase))

theorem planePhaseZero_sound (i : SpaceIndex) (phase : ℕ → ℤ)
    (h : planePhaseZero i phase = true) (m : Occupation) :
    (∑ b : Fin 256, ∑ p : Source48Label,
      forwardRecordRow (globalBlockRecords b) i p m * phase (residualPhase i p)) = 0 := by
  rw [← planePhaseRecords_sum]
  exact SparseAccumulator.zero_certificate 24 _ (planePhaseRecords_bounded i phase)
    h m.val m.isLt

#print axioms planePhaseZero_sound

end FCP.BFSSFixed52
