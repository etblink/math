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

/-- Exact finite sorting of the existing admissible triple labels. -/
theorem tripleSupport_sort_literal : ∀ x : TripleLabel,
    (tripleSupport x).sort (· ≤ ·) =
      if x.1.2 < planeLeft x.1.1 then
        [x.1.2, planeLeft x.1.1, planeRight x.1.1]
      else [planeLeft x.1.1, planeRight x.1.1, x.1.2] := by
  decide

/-- The literal G2 order has positive sign in both possible cases. -/
theorem originalGamma_ordered_triple_word (M : AlgebraData 2) (x : TripleLabel) :
    M.gamma x.1.2 * M.gamma (planeLeft x.1.1) * M.gamma (planeRight x.1.1) =
      OAI.BFSSGamma.word M.gamma (tripleSupport x) := by
  have hs := tripleSupport_sort_literal x
  rcases thirdAxis_outside x with h | h
  · rw [if_pos h] at hs
    rw [OAI.BFSSGamma.word, hs]
    simp [Matrix.mul_assoc]
  · have hn : ¬ x.1.2 < planeLeft x.1.1 := by
      intro h'
      exact x.2.1 (le_antisymm (le_of_lt h') (by
        have hh : planeLeft x.1.1 ≤ planeRight x.1.1 := by
          change 2 * x.1.1.val ≤ 2 * x.1.1.val + 1
          omega
        exact hh.trans (le_of_lt h)))
    rw [if_neg hn] at hs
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
  rw [originalHardyY, hsum]
  simp only [OAI.BFSSGamma.word_singleton M.gamma M.gamma_clifford]

#print axioms tripleSupport_sort_literal
#print axioms originalGamma_ordered_triple_word
#print axioms originalHardyY_plane_word_expansion

end
end FCP.BFSSP3AuxHardyG16OrderedWordAdapter
