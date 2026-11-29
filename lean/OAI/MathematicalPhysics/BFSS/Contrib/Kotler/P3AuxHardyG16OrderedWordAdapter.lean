import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG16TripleSupportDiagnostic
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG2OriginalPlaneCoefficientTrace
import OAI.MathematicalPhysics.BFSS.GammaIdentity

/-! G16 D1B1: canonical ordered products for the literal four planes.
No new Frobenius or Hardy bound is asserted here. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG16OrderedWordAdapter
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyG16TripleSupportDiagnostic
open FCP.BFSSP3AuxHardyG2OriginalPlaneCoefficientTrace
open scoped BigOperators

/-- Characterize sorting by the increasing list, without reducing the
noncomputational Finset.sort implementation. -/
private theorem sort_increasing_triple (a b c : Fin 9)
    (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset (Fin 9)).sort (· ≤ ·) = [a, b, c] := by
  have hac : a < c := lt_trans hab hbc
  have hn : ([a, b, c] : List (Fin 9)).Nodup := by
    simp [ne_of_lt hab, ne_of_lt hac, ne_of_lt hbc]
  have hp : ([a, b, c] : List (Fin 9)).Pairwise (· ≤ ·) := by
    simp [le_of_lt hab, le_of_lt hac, le_of_lt hbc]
  have hs : ([a, b, c] : List (Fin 9)).toFinset = {a, b, c} := by
    ext d
    simp
  rw [← hs]
  exact (List.toFinset_sort (· ≤ ·) hn).2 hp

/-- Exact finite sorting of the existing admissible triple labels. -/
theorem tripleSupport_sort_literal : ∀ x : TripleLabel,
    (tripleSupport x).sort (· ≤ ·) =
      if x.1.2 < planeLeft x.1.1 then
        [x.1.2, planeLeft x.1.1, planeRight x.1.1]
      else [planeLeft x.1.1, planeRight x.1.1, x.1.2] := by
  intro x
  have hij : planeLeft x.1.1 < planeRight x.1.1 := by
    change 2 * x.1.1.val < 2 * x.1.1.val + 1
    omega
  rcases thirdAxis_outside x with h | h
  · rw [ite_eq_left h]
    have hs : tripleSupport x =
        {x.1.2, planeLeft x.1.1, planeRight x.1.1} := by
      ext d
      simp [tripleSupport, or_comm, or_left_comm, or_assoc]
    rw [hs]
    exact sort_increasing_triple _ _ _ h hij
  · have hn : ¬ x.1.2 < planeLeft x.1.1 :=
      not_lt_of_ge (le_of_lt (lt_trans hij h))
    rw [ite_eq_right hn]
    exact sort_increasing_triple _ _ _ hij h

/-- The literal G2 order has positive sign in both possible cases. -/
theorem originalGamma_ordered_triple_word (M : AlgebraData 2) (x : TripleLabel) :
    M.gamma x.1.2 * M.gamma (planeLeft x.1.1) * M.gamma (planeRight x.1.1) =
      OAI.BFSSGamma.word M.gamma (tripleSupport x) := by
  have hs := tripleSupport_sort_literal x
  rcases thirdAxis_outside x with h | h
  · rw [ite_eq_left h] at hs
    rw [OAI.BFSSGamma.word, hs]
    simp [Matrix.mul_assoc]
  · have hn : ¬ x.1.2 < planeLeft x.1.1 := by
      have hh : planeLeft x.1.1 ≤ planeRight x.1.1 := by
        change 2 * x.1.1.val ≤ 2 * x.1.1.val + 1
        omega
      exact not_lt_of_ge (hh.trans (le_of_lt h))
    rw [ite_eq_right hn] at hs
    rw [OAI.BFSSGamma.word, hs]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [OAI.BFSSGamma.gamma_anti M.gamma M.gamma_clifford x.2.1, neg_mul,
      Matrix.mul_assoc, OAI.BFSSGamma.gamma_anti M.gamma M.gamma_clifford x.2.2,
      mul_neg, neg_neg]

/-- Bind the original coefficient, retaining its singleton signs and
filtered triple support, to canonical gamma words. -/
theorem originalHardyY_plane_word_expansion (M : AlgebraData 2)
    (t : Fin 4) (X : Boson 2) (A : ColorIndex 2) :
    originalHardyY M (planeLeft t) (planeRight t) X A =
      (1 / 16 : ℝ) •
        (X (planeLeft t, A) • OAI.BFSSGamma.word M.gamma {planeRight t} -
          X (planeRight t, A) • OAI.BFSSGamma.word M.gamma {planeLeft t}) +
      (1 / 56 : ℝ) •
        ∑ k ∈ Finset.univ.filter (fun k : SpaceIndex =>
          k ≠ planeLeft t ∧ k ≠ planeRight t),
          X (k, A) • OAI.BFSSGamma.word M.gamma {planeLeft t, planeRight t, k} := by
  have hsum :
      (∑ k ∈ Finset.univ.filter (fun k : SpaceIndex =>
        k ≠ planeLeft t ∧ k ≠ planeRight t),
        X (k, A) • (M.gamma k * M.gamma (planeLeft t) * M.gamma (planeRight t))) =
      ∑ k ∈ Finset.univ.filter (fun k : SpaceIndex =>
        k ≠ planeLeft t ∧ k ≠ planeRight t),
        X (k, A) • OAI.BFSSGamma.word M.gamma {planeLeft t, planeRight t, k} := by
    apply Finset.sum_congr rfl
    intro k hk
    let x : TripleLabel := ⟨(t, k), (Finset.mem_filter.mp hk).2⟩
    exact congrArg (fun w : GammaMatrix => X (k, A) • w)
      (originalGamma_ordered_triple_word M x)
  simp only [originalHardyY, hsum, OAI.BFSSGamma.word_singleton M.gamma M.gamma_clifford]

#print axioms tripleSupport_sort_literal
#print axioms originalGamma_ordered_triple_word
#print axioms originalHardyY_plane_word_expansion

end
end FCP.BFSSP3AuxHardyG16OrderedWordAdapter
