import NativeGenerators
import NativeTermData

/-! LOCAL CANDIDATE (not staged, not qualified). The certificate's term lists are Lean's generators.

* `tn g` (the literal list used by the certificate) is the nonzero part of `(genL g).map lt`, where `genL g`
  is the Lean-defined term list of generator `g` (star planes `0..7`, commutators `8..35`, colour planes
  `36, 37`); checked by `decide`, one generator at a time.
* `fn g = (tn g).map toFast`, and every coefficient is a unit, so `genRow g m` is the reference row.
* `invariant_rows`: for `v` annihilated by Lean's eight star-plane generators and colour generators `1, 2`,
  every generator row vanishes at every output state. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.NativeTermLink
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52 FCP.BFSSMSYPackedCarrier
open FCP.BFSSP3AuxHardyG18G FCP.BFSSMSYPackedColor FCP.BFSSSU2PhysicalDomainL6G6K
open FCP.NativePhase FCP.NativeCompute FCP.NativeGenerators FCP.NativeTermData FCP.NativeExact
open FCP.NativePackedEquations

/-- Commutator generator `8 + k` is the plane pair `pairs[k]` (lexicographic, `i < j < 8`). -/
def pairs : List (ℕ × ℕ) := (List.range 8).flatMap fun i => ((List.range 8).filter (i < ·)).map fun j => (i, j)

theorem pairs_length : pairs.length = 28 := by decide

def pi (g : ℕ) : SpaceIndex := ⟨(pairs.getD (g - 8) (0, 1)).1 % 9, Nat.mod_lt _ (by norm_num)⟩
def pj (g : ℕ) : SpaceIndex := ⟨(pairs.getD (g - 8) (0, 1)).2 % 9, Nat.mod_lt _ (by norm_num)⟩

noncomputable def genL (g : ℕ) : List LTerm :=
  if g < 8 then starL ⟨g % 9, Nat.mod_lt _ (by norm_num)⟩
  else if g < 36 then commL (pi g) (pj g)
  else if g = 36 then colL (0 : Fin 3) (2 : Fin 3) else colL (0 : Fin 3) (1 : Fin 3)

def nz (T : List Term) : List Term := T.filter fun u => u.2.2.2.2 ≠ 0

theorem tn_eq_0 : tn 0 = nz ((genL 0).map lt) := by decide +kernel
theorem fn_eq_0 : fn 0 = (tn 0).map toFast := by rfl
theorem tn_unit_0 : ∀ u ∈ tn 0, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_1 : tn 1 = nz ((genL 1).map lt) := by decide +kernel
theorem fn_eq_1 : fn 1 = (tn 1).map toFast := by rfl
theorem tn_unit_1 : ∀ u ∈ tn 1, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_2 : tn 2 = nz ((genL 2).map lt) := by decide +kernel
theorem fn_eq_2 : fn 2 = (tn 2).map toFast := by rfl
theorem tn_unit_2 : ∀ u ∈ tn 2, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_3 : tn 3 = nz ((genL 3).map lt) := by decide +kernel
theorem fn_eq_3 : fn 3 = (tn 3).map toFast := by rfl
theorem tn_unit_3 : ∀ u ∈ tn 3, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_4 : tn 4 = nz ((genL 4).map lt) := by decide +kernel
theorem fn_eq_4 : fn 4 = (tn 4).map toFast := by rfl
theorem tn_unit_4 : ∀ u ∈ tn 4, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_5 : tn 5 = nz ((genL 5).map lt) := by decide +kernel
theorem fn_eq_5 : fn 5 = (tn 5).map toFast := by rfl
theorem tn_unit_5 : ∀ u ∈ tn 5, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_6 : tn 6 = nz ((genL 6).map lt) := by decide +kernel
theorem fn_eq_6 : fn 6 = (tn 6).map toFast := by rfl
theorem tn_unit_6 : ∀ u ∈ tn 6, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_7 : tn 7 = nz ((genL 7).map lt) := by decide +kernel
theorem fn_eq_7 : fn 7 = (tn 7).map toFast := by rfl
theorem tn_unit_7 : ∀ u ∈ tn 7, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_8 : tn 8 = nz ((genL 8).map lt) := by decide +kernel
theorem fn_eq_8 : fn 8 = (tn 8).map toFast := by rfl
theorem tn_unit_8 : ∀ u ∈ tn 8, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_9 : tn 9 = nz ((genL 9).map lt) := by decide +kernel
theorem fn_eq_9 : fn 9 = (tn 9).map toFast := by rfl
theorem tn_unit_9 : ∀ u ∈ tn 9, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_10 : tn 10 = nz ((genL 10).map lt) := by decide +kernel
theorem fn_eq_10 : fn 10 = (tn 10).map toFast := by rfl
theorem tn_unit_10 : ∀ u ∈ tn 10, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_11 : tn 11 = nz ((genL 11).map lt) := by decide +kernel
theorem fn_eq_11 : fn 11 = (tn 11).map toFast := by rfl
theorem tn_unit_11 : ∀ u ∈ tn 11, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_12 : tn 12 = nz ((genL 12).map lt) := by decide +kernel
theorem fn_eq_12 : fn 12 = (tn 12).map toFast := by rfl
theorem tn_unit_12 : ∀ u ∈ tn 12, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_13 : tn 13 = nz ((genL 13).map lt) := by decide +kernel
theorem fn_eq_13 : fn 13 = (tn 13).map toFast := by rfl
theorem tn_unit_13 : ∀ u ∈ tn 13, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_14 : tn 14 = nz ((genL 14).map lt) := by decide +kernel
theorem fn_eq_14 : fn 14 = (tn 14).map toFast := by rfl
theorem tn_unit_14 : ∀ u ∈ tn 14, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_15 : tn 15 = nz ((genL 15).map lt) := by decide +kernel
theorem fn_eq_15 : fn 15 = (tn 15).map toFast := by rfl
theorem tn_unit_15 : ∀ u ∈ tn 15, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_16 : tn 16 = nz ((genL 16).map lt) := by decide +kernel
theorem fn_eq_16 : fn 16 = (tn 16).map toFast := by rfl
theorem tn_unit_16 : ∀ u ∈ tn 16, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_17 : tn 17 = nz ((genL 17).map lt) := by decide +kernel
theorem fn_eq_17 : fn 17 = (tn 17).map toFast := by rfl
theorem tn_unit_17 : ∀ u ∈ tn 17, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_18 : tn 18 = nz ((genL 18).map lt) := by decide +kernel
theorem fn_eq_18 : fn 18 = (tn 18).map toFast := by rfl
theorem tn_unit_18 : ∀ u ∈ tn 18, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_19 : tn 19 = nz ((genL 19).map lt) := by decide +kernel
theorem fn_eq_19 : fn 19 = (tn 19).map toFast := by rfl
theorem tn_unit_19 : ∀ u ∈ tn 19, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_20 : tn 20 = nz ((genL 20).map lt) := by decide +kernel
theorem fn_eq_20 : fn 20 = (tn 20).map toFast := by rfl
theorem tn_unit_20 : ∀ u ∈ tn 20, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_21 : tn 21 = nz ((genL 21).map lt) := by decide +kernel
theorem fn_eq_21 : fn 21 = (tn 21).map toFast := by rfl
theorem tn_unit_21 : ∀ u ∈ tn 21, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_22 : tn 22 = nz ((genL 22).map lt) := by decide +kernel
theorem fn_eq_22 : fn 22 = (tn 22).map toFast := by rfl
theorem tn_unit_22 : ∀ u ∈ tn 22, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_23 : tn 23 = nz ((genL 23).map lt) := by decide +kernel
theorem fn_eq_23 : fn 23 = (tn 23).map toFast := by rfl
theorem tn_unit_23 : ∀ u ∈ tn 23, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_24 : tn 24 = nz ((genL 24).map lt) := by decide +kernel
theorem fn_eq_24 : fn 24 = (tn 24).map toFast := by rfl
theorem tn_unit_24 : ∀ u ∈ tn 24, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_25 : tn 25 = nz ((genL 25).map lt) := by decide +kernel
theorem fn_eq_25 : fn 25 = (tn 25).map toFast := by rfl
theorem tn_unit_25 : ∀ u ∈ tn 25, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_26 : tn 26 = nz ((genL 26).map lt) := by decide +kernel
theorem fn_eq_26 : fn 26 = (tn 26).map toFast := by rfl
theorem tn_unit_26 : ∀ u ∈ tn 26, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_27 : tn 27 = nz ((genL 27).map lt) := by decide +kernel
theorem fn_eq_27 : fn 27 = (tn 27).map toFast := by rfl
theorem tn_unit_27 : ∀ u ∈ tn 27, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_28 : tn 28 = nz ((genL 28).map lt) := by decide +kernel
theorem fn_eq_28 : fn 28 = (tn 28).map toFast := by rfl
theorem tn_unit_28 : ∀ u ∈ tn 28, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_29 : tn 29 = nz ((genL 29).map lt) := by decide +kernel
theorem fn_eq_29 : fn 29 = (tn 29).map toFast := by rfl
theorem tn_unit_29 : ∀ u ∈ tn 29, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_30 : tn 30 = nz ((genL 30).map lt) := by decide +kernel
theorem fn_eq_30 : fn 30 = (tn 30).map toFast := by rfl
theorem tn_unit_30 : ∀ u ∈ tn 30, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_31 : tn 31 = nz ((genL 31).map lt) := by decide +kernel
theorem fn_eq_31 : fn 31 = (tn 31).map toFast := by rfl
theorem tn_unit_31 : ∀ u ∈ tn 31, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_32 : tn 32 = nz ((genL 32).map lt) := by decide +kernel
theorem fn_eq_32 : fn 32 = (tn 32).map toFast := by rfl
theorem tn_unit_32 : ∀ u ∈ tn 32, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_33 : tn 33 = nz ((genL 33).map lt) := by decide +kernel
theorem fn_eq_33 : fn 33 = (tn 33).map toFast := by rfl
theorem tn_unit_33 : ∀ u ∈ tn 33, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_34 : tn 34 = nz ((genL 34).map lt) := by decide +kernel
theorem fn_eq_34 : fn 34 = (tn 34).map toFast := by rfl
theorem tn_unit_34 : ∀ u ∈ tn 34, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_35 : tn 35 = nz ((genL 35).map lt) := by decide +kernel
theorem fn_eq_35 : fn 35 = (tn 35).map toFast := by rfl
theorem tn_unit_35 : ∀ u ∈ tn 35, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_36 : tn 36 = nz ((genL 36).map lt) := by decide +kernel
theorem fn_eq_36 : fn 36 = (tn 36).map toFast := by rfl
theorem tn_unit_36 : ∀ u ∈ tn 36, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel
theorem tn_eq_37 : tn 37 = nz ((genL 37).map lt) := by decide +kernel
theorem fn_eq_37 : fn 37 = (tn 37).map toFast := by rfl
theorem tn_unit_37 : ∀ u ∈ tn 37, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by decide +kernel

theorem tn_eq (g : ℕ) (hg : g < 38) : tn g = nz ((genL g).map lt) := by
  interval_cases g
  · exact tn_eq_0
  · exact tn_eq_1
  · exact tn_eq_2
  · exact tn_eq_3
  · exact tn_eq_4
  · exact tn_eq_5
  · exact tn_eq_6
  · exact tn_eq_7
  · exact tn_eq_8
  · exact tn_eq_9
  · exact tn_eq_10
  · exact tn_eq_11
  · exact tn_eq_12
  · exact tn_eq_13
  · exact tn_eq_14
  · exact tn_eq_15
  · exact tn_eq_16
  · exact tn_eq_17
  · exact tn_eq_18
  · exact tn_eq_19
  · exact tn_eq_20
  · exact tn_eq_21
  · exact tn_eq_22
  · exact tn_eq_23
  · exact tn_eq_24
  · exact tn_eq_25
  · exact tn_eq_26
  · exact tn_eq_27
  · exact tn_eq_28
  · exact tn_eq_29
  · exact tn_eq_30
  · exact tn_eq_31
  · exact tn_eq_32
  · exact tn_eq_33
  · exact tn_eq_34
  · exact tn_eq_35
  · exact tn_eq_36
  · exact tn_eq_37

theorem tn_unit (g : ℕ) (hg : g < 38) : ∀ u ∈ tn g, u.2.2.2.2 = 1 ∨ u.2.2.2.2 = -1 := by
  interval_cases g
  · exact tn_unit_0
  · exact tn_unit_1
  · exact tn_unit_2
  · exact tn_unit_3
  · exact tn_unit_4
  · exact tn_unit_5
  · exact tn_unit_6
  · exact tn_unit_7
  · exact tn_unit_8
  · exact tn_unit_9
  · exact tn_unit_10
  · exact tn_unit_11
  · exact tn_unit_12
  · exact tn_unit_13
  · exact tn_unit_14
  · exact tn_unit_15
  · exact tn_unit_16
  · exact tn_unit_17
  · exact tn_unit_18
  · exact tn_unit_19
  · exact tn_unit_20
  · exact tn_unit_21
  · exact tn_unit_22
  · exact tn_unit_23
  · exact tn_unit_24
  · exact tn_unit_25
  · exact tn_unit_26
  · exact tn_unit_27
  · exact tn_unit_28
  · exact tn_unit_29
  · exact tn_unit_30
  · exact tn_unit_31
  · exact tn_unit_32
  · exact tn_unit_33
  · exact tn_unit_34
  · exact tn_unit_35
  · exact tn_unit_36
  · exact tn_unit_37

theorem fn_eq (g : ℕ) (hg : g < 38) : fn g = (tn g).map toFast := by
  interval_cases g
  · exact fn_eq_0
  · exact fn_eq_1
  · exact fn_eq_2
  · exact fn_eq_3
  · exact fn_eq_4
  · exact fn_eq_5
  · exact fn_eq_6
  · exact fn_eq_7
  · exact fn_eq_8
  · exact fn_eq_9
  · exact fn_eq_10
  · exact fn_eq_11
  · exact fn_eq_12
  · exact fn_eq_13
  · exact fn_eq_14
  · exact fn_eq_15
  · exact fn_eq_16
  · exact fn_eq_17
  · exact fn_eq_18
  · exact fn_eq_19
  · exact fn_eq_20
  · exact fn_eq_21
  · exact fn_eq_22
  · exact fn_eq_23
  · exact fn_eq_24
  · exact fn_eq_25
  · exact fn_eq_26
  · exact fn_eq_27
  · exact fn_eq_28
  · exact fn_eq_29
  · exact fn_eq_30
  · exact fn_eq_31
  · exact fn_eq_32
  · exact fn_eq_33
  · exact fn_eq_34
  · exact fn_eq_35
  · exact fn_eq_36
  · exact fn_eq_37

/-- Zero-coefficient terms contribute nothing. -/
theorem rowN_nz (x : PackedCoordinates) (m : Fin (2 ^ 24)) : ∀ T : List Term, rowN x m (nz T) = rowN x m T
  | [] => rfl
  | u :: T => by
    have ih := rowN_nz x m T
    unfold nz at ih ⊢
    by_cases h : u.2.2.2.2 = 0
    · rw [List.filter_cons_of_neg (by simp [h])]
      simp only [rowN, List.map_cons, List.sum_cons, h, Int.cast_zero, zero_mul, zero_add] at ih ⊢
      exact ih
    · rw [List.filter_cons_of_pos (by simp [h])]
      simp only [rowN, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

/-- The reference row value as a Gaussian rational. -/
theorem toC_termVal (pm : ℕ) (u : Term) :
    toC (termVal pm u) = (u.2.2.2.2 : ℂ) * iPow (phaseExp pm u.1 u.2.1 u.2.2.1 u.2.2.2.1) := by
  simp only [termVal, toC, Nat.cast_one, div_one]
  have h4 : phaseExp pm u.1 u.2.1 u.2.2.1 u.2.2.2.1 < 4 := Nat.mod_lt _ (by norm_num)
  generalize phaseExp pm u.1 u.2.1 u.2.2.1 u.2.2.2.1 = e at h4 ⊢
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with h | h | h | h <;>
    · subst h
      simp [re4, im4, iPow, pow_succ]

/-- `genRow` evaluates the reference row. -/
theorem genRow_sum (x : PackedCoordinates) (g : ℕ) (hg : g < 38) (m : Fin (2 ^ 24)) :
    ((genRow g m.val).map fun t => toC t.2 * xN x t.1).sum = rowN x m (tn g) := by
  have hm := m.isLt
  rw [genRow, ite_eq_left (show g < 38 ∧ m.val < 2 ^ 24 from ⟨hg, hm⟩), fn_eq g hg, fastRow_eq _ (tn_unit g hg)]
  unfold genRowT rowN
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp, termState, toC_termVal]

variable (v : Fermion 2)

theorem star_row_zero (i : SpaceIndex) (hi : i ≠ 8) (x : PackedCoordinates)
    (h : packedBivectorAction (planeMatrix pairedAlgebraData i) x = 0) (m : Fin (2 ^ 24)) :
    rowC x m (starL i) = 0 := by
  have e := star_eval i hi x m
  rw [h] at e
  have e0 : (0 : PackedCoordinates) m = 0 := rfl
  rw [e0] at e
  have : rowC x m (starL i) = 8 * ((1 / 8 : ℂ) * rowC x m (starL i)) := by ring
  rw [this, ← e, mul_zero]

theorem comm_row_zero (i j : SpaceIndex) (hi : i ≠ 8) (hj : j ≠ 8) (x : PackedCoordinates)
    (h : packedBivectorAction (planeMatrix pairedAlgebraData i * planeMatrix pairedAlgebraData j -
      planeMatrix pairedAlgebraData j * planeMatrix pairedAlgebraData i) x = 0) (m : Fin (2 ^ 24)) :
    rowC x m (commL i j) = 0 := by
  have e := comm_eval i j hi hj x m
  rw [h] at e
  have e0 : (0 : PackedCoordinates) m = 0 := rfl
  rw [e0] at e
  have : rowC x m (commL i j) = 8 * ((1 / 8 : ℂ) * rowC x m (commL i j)) := by ring
  rw [this, ← e, mul_zero]

theorem col_row_zero (a b : ColorIndex 2) (x : PackedCoordinates) (h : packedColorPlane a b x = 0)
    (m : Fin (2 ^ 24)) : rowC x m (colL a b) = 0 := by
  rw [← col_eval, h]; rfl

section Rows
variable (hv : ∀ i : SpaceIndex, i ≠ 8 → planeK pairedAlgebraData i v = 0)
  (hc1 : sourceFiberFermionColorGenerator pairedAlgebraData (1 : Fin 3) v = 0)
  (hc2 : sourceFiberFermionColorGenerator pairedAlgebraData (2 : Fin 3) v = 0)
include hv hc1 hc2

theorem row_zero_0 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 0) = 0 := by
  change rowC _ m (starL 0) = 0
  exact star_row_zero 0 (by decide) _ (star_packed 0 v (hv 0 (by decide))) m

theorem row_zero_1 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 1) = 0 := by
  change rowC _ m (starL 1) = 0
  exact star_row_zero 1 (by decide) _ (star_packed 1 v (hv 1 (by decide))) m

theorem row_zero_2 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 2) = 0 := by
  change rowC _ m (starL 2) = 0
  exact star_row_zero 2 (by decide) _ (star_packed 2 v (hv 2 (by decide))) m

theorem row_zero_3 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 3) = 0 := by
  change rowC _ m (starL 3) = 0
  exact star_row_zero 3 (by decide) _ (star_packed 3 v (hv 3 (by decide))) m

theorem row_zero_4 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 4) = 0 := by
  change rowC _ m (starL 4) = 0
  exact star_row_zero 4 (by decide) _ (star_packed 4 v (hv 4 (by decide))) m

theorem row_zero_5 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 5) = 0 := by
  change rowC _ m (starL 5) = 0
  exact star_row_zero 5 (by decide) _ (star_packed 5 v (hv 5 (by decide))) m

theorem row_zero_6 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 6) = 0 := by
  change rowC _ m (starL 6) = 0
  exact star_row_zero 6 (by decide) _ (star_packed 6 v (hv 6 (by decide))) m

theorem row_zero_7 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 7) = 0 := by
  change rowC _ m (starL 7) = 0
  exact star_row_zero 7 (by decide) _ (star_packed 7 v (hv 7 (by decide))) m

theorem row_zero_8 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 8) = 0 := by
  change rowC _ m (commL 0 1) = 0
  exact comm_row_zero 0 1 (by decide) (by decide) _ (comm_packed 0 1 v (hv 0 (by decide)) (hv 1 (by decide))) m

theorem row_zero_9 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 9) = 0 := by
  change rowC _ m (commL 0 2) = 0
  exact comm_row_zero 0 2 (by decide) (by decide) _ (comm_packed 0 2 v (hv 0 (by decide)) (hv 2 (by decide))) m

theorem row_zero_10 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 10) = 0 := by
  change rowC _ m (commL 0 3) = 0
  exact comm_row_zero 0 3 (by decide) (by decide) _ (comm_packed 0 3 v (hv 0 (by decide)) (hv 3 (by decide))) m

theorem row_zero_11 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 11) = 0 := by
  change rowC _ m (commL 0 4) = 0
  exact comm_row_zero 0 4 (by decide) (by decide) _ (comm_packed 0 4 v (hv 0 (by decide)) (hv 4 (by decide))) m

theorem row_zero_12 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 12) = 0 := by
  change rowC _ m (commL 0 5) = 0
  exact comm_row_zero 0 5 (by decide) (by decide) _ (comm_packed 0 5 v (hv 0 (by decide)) (hv 5 (by decide))) m

theorem row_zero_13 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 13) = 0 := by
  change rowC _ m (commL 0 6) = 0
  exact comm_row_zero 0 6 (by decide) (by decide) _ (comm_packed 0 6 v (hv 0 (by decide)) (hv 6 (by decide))) m

theorem row_zero_14 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 14) = 0 := by
  change rowC _ m (commL 0 7) = 0
  exact comm_row_zero 0 7 (by decide) (by decide) _ (comm_packed 0 7 v (hv 0 (by decide)) (hv 7 (by decide))) m

theorem row_zero_15 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 15) = 0 := by
  change rowC _ m (commL 1 2) = 0
  exact comm_row_zero 1 2 (by decide) (by decide) _ (comm_packed 1 2 v (hv 1 (by decide)) (hv 2 (by decide))) m

theorem row_zero_16 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 16) = 0 := by
  change rowC _ m (commL 1 3) = 0
  exact comm_row_zero 1 3 (by decide) (by decide) _ (comm_packed 1 3 v (hv 1 (by decide)) (hv 3 (by decide))) m

theorem row_zero_17 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 17) = 0 := by
  change rowC _ m (commL 1 4) = 0
  exact comm_row_zero 1 4 (by decide) (by decide) _ (comm_packed 1 4 v (hv 1 (by decide)) (hv 4 (by decide))) m

theorem row_zero_18 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 18) = 0 := by
  change rowC _ m (commL 1 5) = 0
  exact comm_row_zero 1 5 (by decide) (by decide) _ (comm_packed 1 5 v (hv 1 (by decide)) (hv 5 (by decide))) m

theorem row_zero_19 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 19) = 0 := by
  change rowC _ m (commL 1 6) = 0
  exact comm_row_zero 1 6 (by decide) (by decide) _ (comm_packed 1 6 v (hv 1 (by decide)) (hv 6 (by decide))) m

theorem row_zero_20 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 20) = 0 := by
  change rowC _ m (commL 1 7) = 0
  exact comm_row_zero 1 7 (by decide) (by decide) _ (comm_packed 1 7 v (hv 1 (by decide)) (hv 7 (by decide))) m

theorem row_zero_21 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 21) = 0 := by
  change rowC _ m (commL 2 3) = 0
  exact comm_row_zero 2 3 (by decide) (by decide) _ (comm_packed 2 3 v (hv 2 (by decide)) (hv 3 (by decide))) m

theorem row_zero_22 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 22) = 0 := by
  change rowC _ m (commL 2 4) = 0
  exact comm_row_zero 2 4 (by decide) (by decide) _ (comm_packed 2 4 v (hv 2 (by decide)) (hv 4 (by decide))) m

theorem row_zero_23 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 23) = 0 := by
  change rowC _ m (commL 2 5) = 0
  exact comm_row_zero 2 5 (by decide) (by decide) _ (comm_packed 2 5 v (hv 2 (by decide)) (hv 5 (by decide))) m

theorem row_zero_24 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 24) = 0 := by
  change rowC _ m (commL 2 6) = 0
  exact comm_row_zero 2 6 (by decide) (by decide) _ (comm_packed 2 6 v (hv 2 (by decide)) (hv 6 (by decide))) m

theorem row_zero_25 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 25) = 0 := by
  change rowC _ m (commL 2 7) = 0
  exact comm_row_zero 2 7 (by decide) (by decide) _ (comm_packed 2 7 v (hv 2 (by decide)) (hv 7 (by decide))) m

theorem row_zero_26 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 26) = 0 := by
  change rowC _ m (commL 3 4) = 0
  exact comm_row_zero 3 4 (by decide) (by decide) _ (comm_packed 3 4 v (hv 3 (by decide)) (hv 4 (by decide))) m

theorem row_zero_27 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 27) = 0 := by
  change rowC _ m (commL 3 5) = 0
  exact comm_row_zero 3 5 (by decide) (by decide) _ (comm_packed 3 5 v (hv 3 (by decide)) (hv 5 (by decide))) m

theorem row_zero_28 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 28) = 0 := by
  change rowC _ m (commL 3 6) = 0
  exact comm_row_zero 3 6 (by decide) (by decide) _ (comm_packed 3 6 v (hv 3 (by decide)) (hv 6 (by decide))) m

theorem row_zero_29 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 29) = 0 := by
  change rowC _ m (commL 3 7) = 0
  exact comm_row_zero 3 7 (by decide) (by decide) _ (comm_packed 3 7 v (hv 3 (by decide)) (hv 7 (by decide))) m

theorem row_zero_30 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 30) = 0 := by
  change rowC _ m (commL 4 5) = 0
  exact comm_row_zero 4 5 (by decide) (by decide) _ (comm_packed 4 5 v (hv 4 (by decide)) (hv 5 (by decide))) m

theorem row_zero_31 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 31) = 0 := by
  change rowC _ m (commL 4 6) = 0
  exact comm_row_zero 4 6 (by decide) (by decide) _ (comm_packed 4 6 v (hv 4 (by decide)) (hv 6 (by decide))) m

theorem row_zero_32 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 32) = 0 := by
  change rowC _ m (commL 4 7) = 0
  exact comm_row_zero 4 7 (by decide) (by decide) _ (comm_packed 4 7 v (hv 4 (by decide)) (hv 7 (by decide))) m

theorem row_zero_33 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 33) = 0 := by
  change rowC _ m (commL 5 6) = 0
  exact comm_row_zero 5 6 (by decide) (by decide) _ (comm_packed 5 6 v (hv 5 (by decide)) (hv 6 (by decide))) m

theorem row_zero_34 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 34) = 0 := by
  change rowC _ m (commL 5 7) = 0
  exact comm_row_zero 5 7 (by decide) (by decide) _ (comm_packed 5 7 v (hv 5 (by decide)) (hv 7 (by decide))) m

theorem row_zero_35 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 35) = 0 := by
  change rowC _ m (commL 6 7) = 0
  exact comm_row_zero 6 7 (by decide) (by decide) _ (comm_packed 6 7 v (hv 6 (by decide)) (hv 7 (by decide))) m

theorem row_zero_36 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 36) = 0 := by
  change rowC _ m (colL (0 : Fin 3) (2 : Fin 3)) = 0
  exact col_row_zero (0 : Fin 3) (2 : Fin 3) _ (colour1_packed v hc1) m

theorem row_zero_37 (m : Fin (2 ^ 24)) : rowC (packedCarrier.symm v) m (genL 37) = 0 := by
  change rowC _ m (colL (0 : Fin 3) (1 : Fin 3)) = 0
  exact col_row_zero (0 : Fin 3) (1 : Fin 3) _ (colour2_packed v hc2) m

/-- Every generator row vanishes for an invariant vector. -/
theorem invariant_rows (g : ℕ) (hg : g < 38) (m : Fin (2 ^ 24)) :
    rowN (packedCarrier.symm v) m (tn g) = 0 := by
  rw [tn_eq g hg, rowN_nz, ← rowC_eq_rowN]
  interval_cases g
  · exact row_zero_0 v hv hc1 hc2 m
  · exact row_zero_1 v hv hc1 hc2 m
  · exact row_zero_2 v hv hc1 hc2 m
  · exact row_zero_3 v hv hc1 hc2 m
  · exact row_zero_4 v hv hc1 hc2 m
  · exact row_zero_5 v hv hc1 hc2 m
  · exact row_zero_6 v hv hc1 hc2 m
  · exact row_zero_7 v hv hc1 hc2 m
  · exact row_zero_8 v hv hc1 hc2 m
  · exact row_zero_9 v hv hc1 hc2 m
  · exact row_zero_10 v hv hc1 hc2 m
  · exact row_zero_11 v hv hc1 hc2 m
  · exact row_zero_12 v hv hc1 hc2 m
  · exact row_zero_13 v hv hc1 hc2 m
  · exact row_zero_14 v hv hc1 hc2 m
  · exact row_zero_15 v hv hc1 hc2 m
  · exact row_zero_16 v hv hc1 hc2 m
  · exact row_zero_17 v hv hc1 hc2 m
  · exact row_zero_18 v hv hc1 hc2 m
  · exact row_zero_19 v hv hc1 hc2 m
  · exact row_zero_20 v hv hc1 hc2 m
  · exact row_zero_21 v hv hc1 hc2 m
  · exact row_zero_22 v hv hc1 hc2 m
  · exact row_zero_23 v hv hc1 hc2 m
  · exact row_zero_24 v hv hc1 hc2 m
  · exact row_zero_25 v hv hc1 hc2 m
  · exact row_zero_26 v hv hc1 hc2 m
  · exact row_zero_27 v hv hc1 hc2 m
  · exact row_zero_28 v hv hc1 hc2 m
  · exact row_zero_29 v hv hc1 hc2 m
  · exact row_zero_30 v hv hc1 hc2 m
  · exact row_zero_31 v hv hc1 hc2 m
  · exact row_zero_32 v hv hc1 hc2 m
  · exact row_zero_33 v hv hc1 hc2 m
  · exact row_zero_34 v hv hc1 hc2 m
  · exact row_zero_35 v hv hc1 hc2 m
  · exact row_zero_36 v hv hc1 hc2 m
  · exact row_zero_37 v hv hc1 hc2 m

end Rows

#print axioms tn_eq
#print axioms genRow_sum
#print axioms invariant_rows


end FCP.NativeTermLink
