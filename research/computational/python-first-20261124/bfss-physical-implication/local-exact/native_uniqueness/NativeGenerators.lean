import NativePhase
import NativePackedEquations

/-! LOCAL CANDIDATE (not staged, not qualified). Every generator used by the certificate as a finite list of
Majorana-pair terms, evaluated coordinate-wise.

For each generator family the packed action at an output state `m` is a constant times
`Σ_{(p,q,c) ∈ L} c · (θ_p θ_q x)(m)` for an explicit list `L` of label pairs and integer coefficients:
* star plane `i`: `packedBivectorAction (planeMatrix i)`, constant `1/8`, `L = starL i`;
* commutator `(i, j)`: `packedBivectorAction (M_i M_j - M_j M_i)`, constant `1/8`, `L = commL i j`;
* colour plane `(a, b)`: `packedColorPlane a b`, constant `1`, `L = colL a b`.
`rowN` then rewrites each term with `pair_apply`, giving Gaussian-integer coefficients on the states
`m ⊕ e_p ⊕ e_q`. -/
set_option autoImplicit false

namespace FCP.NativeGenerators
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52 FCP.BFSSMSYPackedCarrier
open FCP.BFSSMSYPackedMask FCP.BFSSP3AuxHardyG18G FCP.BFSSMSYPackedColor FCP.BFSSMSYPackedBilinear
open FCP.NativePhase FCP.NativeCompute
open scoped BigOperators

abbrev Lab := Source48Label
abbrev LTerm := Lab × Lab × ℤ

def lt (t : LTerm) : Term := (t.1.1.val, t.1.2.val, t.2.1.1.val, t.2.1.2.val, t.2.2)

def allLabels : List Lab := (List.finRange 24).flatMap fun i => [(i, 0), (i, 1)]

theorem allLabels_nodup : allLabels.Nodup := by decide
theorem mem_allLabels (p : Lab) : p ∈ allLabels := by
  obtain ⟨i, s⟩ := p
  simp only [allLabels, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  exact ⟨i, by fin_cases s <;> simp⟩

theorem sum_univ_eq {M : Type*} [AddCommMonoid M] (f : Lab → M) :
    ∑ p : Lab, f p = (allLabels.map f).sum := by
  rw [← List.sum_toFinset f allLabels_nodup]
  congr 1

/-- The pair-term sum of a list, at output `m`. -/
noncomputable def rowC (x : PackedCoordinates) (m : Fin (2 ^ 24)) (L : List LTerm) : ℂ :=
  (L.map fun t => (t.2.2 : ℂ) * packedMajorana t.1 (packedMajorana t.2.1 x) m).sum

/-- Coordinates as a function on naturals (zero beyond `2^24`). -/
noncomputable def xN (x : PackedCoordinates) (s : ℕ) : ℂ := if h : s < 2 ^ 24 then x ⟨s, h⟩ else 0

/-- The numeric row: each term gives `c · i^e` on the state `m ⊕ 2^ip ⊕ 2^iq`. -/
noncomputable def rowN (x : PackedCoordinates) (m : Fin (2 ^ 24)) (T : List Term) : ℂ :=
  (T.map fun u => (u.2.2.2.2 : ℂ) * iPow (phaseExp (prefMask m.val) u.1 u.2.1 u.2.2.1 u.2.2.2.1) *
    xN x (m.val ^^^ 2 ^ u.1 ^^^ 2 ^ u.2.2.1)).sum

theorem rowC_eq_rowN (x : PackedCoordinates) (m : Fin (2 ^ 24)) (L : List LTerm) :
    rowC x m L = rowN x m (L.map lt) := by
  unfold rowC rowN
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, lt]
  rw [pair_apply, ← mul_assoc]
  congr 1
  have hlt : (xorMask (xorMask m t.1.1) t.2.1.1).val < 2 ^ 24 := (xorMask (xorMask m t.1.1) t.2.1.1).isLt
  have hv : (xorMask (xorMask m t.1.1) t.2.1.1).val = m.val ^^^ 2 ^ t.1.1.val ^^^ 2 ^ t.2.1.1.val := rfl
  have hlt' : m.val ^^^ 2 ^ t.1.1.val ^^^ 2 ^ t.2.1.1.val < 2 ^ 24 := hv ▸ hlt
  rw [xN, dite_eq_left hlt']
  exact congrArg (fun k => x k) (Fin.ext hv)

/-! Evaluation of sums of packed vectors. -/
theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → PackedCoordinates) (m : Fin (2 ^ 24)) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  simp [WithLp.ofLp_sum]

theorem eval_smul (c : ℂ) (y : PackedCoordinates) (m : Fin (2 ^ 24)) : (c • y) m = c * y m := by
  simp

/-! Star planes. -/
noncomputable def starL (i : SpaceIndex) : List LTerm := allLabels.map fun p => (p, starPartner i p, starRowSign i p)

theorem star_eval (i : SpaceIndex) (hi : i ≠ 8) (x : PackedCoordinates) (m : Fin (2 ^ 24)) :
    packedBivectorAction (planeMatrix pairedAlgebraData i) x m = (1 / 8 : ℂ) * rowC x m (starL i) := by
  rw [packed_star_plane_sparse i hi, eval_sum, sum_univ_eq, rowC, starL, List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp, eval_smul]
  push_cast
  ring

/-! Commutator planes. -/
theorem planeMatrix_mul_entry (i j : SpaceIndex) (hi : i ≠ 8) (hj : j ≠ 8) (p q : Lab) :
    (planeMatrix pairedAlgebraData i * planeMatrix pairedAlgebraData j) p q =
      if q = starPartner j (starPartner i p) then
        (starRowSign i p : ℝ) * starRowSign j (starPartner i p) / 4 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (starPartner i p)]
  · rw [original_star_plane_row i hi, original_star_plane_row j hj, ite_eq_left rfl]
    split_ifs <;> ring
  · intro r _ hr
    rw [original_star_plane_row i hi, ite_eq_right hr, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem partner_comm (i j : SpaceIndex) (p : Lab) :
    starPartner j (starPartner i p) = starPartner i (starPartner j p) := by
  revert i j p; decide

/-- Integer commutator coefficient (the numerator is always even). -/
noncomputable def commCoef (i j : SpaceIndex) (p : Lab) : ℤ :=
  (starRowSign i p * starRowSign j (starPartner i p) - starRowSign j p * starRowSign i (starPartner j p)) / 2

theorem commCoef_even (i j : SpaceIndex) (p : Lab) :
    2 * commCoef i j p =
      starRowSign i p * starRowSign j (starPartner i p) - starRowSign j p * starRowSign i (starPartner j p) := by
  revert i j p; decide

noncomputable def commL (i j : SpaceIndex) : List LTerm :=
  allLabels.map fun p => (p, starPartner j (starPartner i p), commCoef i j p)

theorem comm_entry (i j : SpaceIndex) (hi : i ≠ 8) (hj : j ≠ 8) (p q : Lab) :
    (planeMatrix pairedAlgebraData i * planeMatrix pairedAlgebraData j -
      planeMatrix pairedAlgebraData j * planeMatrix pairedAlgebraData i) p q =
      if q = starPartner j (starPartner i p) then (commCoef i j p : ℝ) / 2 else 0 := by
  rw [Matrix.sub_apply, planeMatrix_mul_entry i j hi hj, planeMatrix_mul_entry j i hj hi, ← partner_comm i j p]
  have he : (commCoef i j p : ℝ) * 2 =
      (starRowSign i p : ℝ) * starRowSign j (starPartner i p) - starRowSign j p * starRowSign i (starPartner j p) := by
    have := commCoef_even i j p
    exact_mod_cast (by linarith : commCoef i j p * 2 = _)
  split_ifs
  · linarith
  · ring

theorem comm_eval (i j : SpaceIndex) (hi : i ≠ 8) (hj : j ≠ 8) (x : PackedCoordinates) (m : Fin (2 ^ 24)) :
    packedBivectorAction (planeMatrix pairedAlgebraData i * planeMatrix pairedAlgebraData j -
      planeMatrix pairedAlgebraData j * planeMatrix pairedAlgebraData i) x m =
      (1 / 8 : ℂ) * rowC x m (commL i j) := by
  unfold packedBivectorAction
  rw [eval_sum, sum_univ_eq, rowC, commL, List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp]
  rw [eval_sum, Finset.sum_eq_single (starPartner j (starPartner i p))]
  · rw [eval_smul, comm_entry i j hi hj, ite_eq_left rfl]
    push_cast; ring
  · intro q _ hq
    rw [eval_smul, comm_entry i j hi hj, ite_eq_right hq]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-! Colour planes. -/
noncomputable def colL (a b : ColorIndex 2) : List LTerm :=
  (List.finRange 16).map fun s => (pairedLabelEquiv (s, a), pairedLabelEquiv (s, b), (1 : ℤ))

theorem packedAction_eq (s : SpinIndex) (a : ColorIndex 2) (c : PackedCoordinates) :
    packedAction s a c = packedMajorana (pairedLabelEquiv (s, a)) c := rfl

theorem col_eval (a b : ColorIndex 2) (x : PackedCoordinates) (m : Fin (2 ^ 24)) :
    packedColorPlane a b x m = rowC x m (colL a b) := by
  unfold packedColorPlane packedContraction
  rw [eval_sum, ← List.sum_ofFn, List.ofFn_eq_map, rowC, colL, List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [Function.comp, eval_smul, packedBilinear, packedAction_eq]
  push_cast; ring

#print axioms star_eval
#print axioms comm_eval
#print axioms rowC_eq_rowN
#print axioms col_eval

end FCP.NativeGenerators
