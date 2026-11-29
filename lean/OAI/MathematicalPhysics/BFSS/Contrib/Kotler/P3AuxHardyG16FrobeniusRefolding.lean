import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG16OrderedWordAdapter
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG16SourceGammaWordFrobenius

/-! G16 D1B2: literal four-plane coefficient Frobenius refolding.
Only finite real matrices; no physical Hardy or norm-domain assertion. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG16FrobeniusRefolding
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyG16OrderedWordAdapter
open FCP.BFSSP3AuxHardyG16SourceGammaWordFrobenius
open FCP.BFSSP3AuxHardyG2OriginalPlaneCoefficientTrace
open scoped BigOperators

abbrev PlaneAxisLabel := Fin 4 × SpaceIndex

/-- The coefficient's axis labels the opposite singleton, or an admissible triple. -/
def labelSupport (p : PlaneAxisLabel) : Finset SpaceIndex :=
  if p.2 = planeLeft p.1 then {planeRight p.1}
  else if p.2 = planeRight p.1 then {planeLeft p.1}
  else {planeLeft p.1, planeRight p.1, p.2}

def labelCoeff (x : SpaceIndex → ℝ) (p : PlaneAxisLabel) : ℝ :=
  if p.2 = planeLeft p.1 then (1 / 16 : ℝ) * x p.2
  else if p.2 = planeRight p.1 then -((1 / 16 : ℝ) * x p.2)
  else (1 / 56 : ℝ) * x p.2

theorem labelSupport_injective : Function.Injective labelSupport := by
  decide

theorem labelSupport_card_le : ∀ p : PlaneAxisLabel, (labelSupport p).card ≤ 4 := by
  decide

/-- Orthogonality refolds a finite sum without expanding any matrix entries. -/
theorem word_sum_frobenius {I : Type*} [Fintype I]
    (M : AlgebraData 2) (s : I → Finset SpaceIndex) (c : I → ℝ)
    (hinj : Function.Injective s) (hcard : ∀ i, (s i).card ≤ 4) :
    Matrix.trace
      ((∑ i : I, c i • OAI.BFSSGamma.word M.gamma (s i)).transpose *
        ∑ i : I, c i • OAI.BFSSGamma.word M.gamma (s i)) =
      ∑ i : I, 16 * (c i)^2 := by
  classical
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j : I, if j = i then 16 * (c i)^2 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        rw [originalGamma_frobenius_self M (s i) (hcard i)]
        simp
        ring
      · have hne : s i ≠ s j := fun hh => h (hinj hh).symm
        rw [originalGamma_frobenius_cross M (s j) (s i) (hcard j) (hcard i) (Ne.symm hne)]
        simp [h]
    _ = _ := by simp

/-- Refold the literal D1B1 expansion, including the negative right-end coefficient. -/
theorem originalHardyY_plane_label_sum (M : AlgebraData 2)
    (t : Fin 4) (X : Boson 2) (A : ColorIndex 2) :
    (∑ k : SpaceIndex, labelCoeff (fun k => X (k,A)) (t,k) •
      OAI.BFSSGamma.word M.gamma (labelSupport (t,k))) =
      originalHardyY M (planeLeft t) (planeRight t) X A := by
  have hij : planeLeft t ≠ planeRight t := by
    intro h
    have hv := congrArg Fin.val h
    change 2 * t.val = 2 * t.val + 1 at hv
    omega
  have hterm (k : SpaceIndex) :
      labelCoeff (fun k => X (k,A)) (t,k) •
        OAI.BFSSGamma.word M.gamma (labelSupport (t,k)) =
      ((if k = planeLeft t then ((1 / 16 : ℝ) * X (k,A)) •
        OAI.BFSSGamma.word M.gamma {planeRight t} else 0) +
      (if k = planeRight t then -(((1 / 16 : ℝ) * X (k,A)) •
        OAI.BFSSGamma.word M.gamma {planeLeft t}) else 0)) +
      (if k ≠ planeLeft t ∧ k ≠ planeRight t then
        ((1 / 56 : ℝ) * X (k,A)) •
          OAI.BFSSGamma.word M.gamma {planeLeft t, planeRight t,k} else 0) := by
    by_cases hl : k = planeLeft t
    · subst k
      simp [labelCoeff, labelSupport, hij]
    · by_cases hr : k = planeRight t
      · subst k
        simp [labelCoeff, labelSupport, Ne.symm hij]
      · simp [labelCoeff, labelSupport, hl, hr]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_filter, originalHardyY_plane_word_expansion]
  simp only [sub_eq_add_neg, smul_add, smul_neg, smul_smul, Finset.smul_sum]

private theorem labelCoeff_sq (x : SpaceIndex → ℝ) (p : PlaneAxisLabel) :
    (labelCoeff x p)^2 =
      (if p.2 = planeLeft p.1 ∨ p.2 = planeRight p.1 then
        (1 / 16 : ℝ)^2 else (1 / 56 : ℝ)^2) * (x p.2)^2 := by
  by_cases hl : p.2 = planeLeft p.1
  · rw [labelCoeff, ite_eq_left hl, ite_eq_left (Or.inl hl)]
    ring
  · by_cases hr : p.2 = planeRight p.1
    · rw [labelCoeff, ite_eq_right hl, ite_eq_left hr, ite_eq_left (Or.inr hr)]
      ring
    · have hn : ¬ (p.2 = planeLeft p.1 ∨ p.2 = planeRight p.1) :=
        fun h => h.elim hl hr
      rw [labelCoeff, ite_eq_right hl, ite_eq_right hr, ite_eq_right hn]
      ring

private theorem axis_weight_sum (k : SpaceIndex) :
    (∑ t : Fin 4, if k = planeLeft t ∨ k = planeRight t then
      (1 / 16 : ℝ)^2 else (1 / 56 : ℝ)^2) =
      (singleCount k : ℝ) / 16^2 + (tripleCount k : ℝ) / 56^2 := by
  unfold singleCount tripleCount
  rw [Finset.sum_ite]
  simp only [not_or, Finset.sum_const, nsmul_eq_mul]
  ring

theorem labelCoeff_axis_sum (x : SpaceIndex → ℝ) (k : SpaceIndex) :
    (∑ t : Fin 4, 16 * (labelCoeff x (t,k))^2) =
      (if k = (8 : SpaceIndex) then (16 : ℝ) / 784 else 61 / 784) * (x k)^2 := by
  simp_rw [labelCoeff_sq]
  rw [← Finset.mul_sum, ← Finset.sum_mul, axis_weight_sum, ← mul_assoc,
    frobeniusWeight_exact]

/-- Exact original per-color four-plane Frobenius coefficient. -/
theorem originalHardyY_fourPlane_frobenius (M : AlgebraData 2)
    (X : Boson 2) (A : ColorIndex 2) :
    Matrix.trace
      ((∑ t : Fin 4, originalHardyY M (planeLeft t) (planeRight t) X A).transpose *
        ∑ t : Fin 4, originalHardyY M (planeLeft t) (planeRight t) X A) =
      ∑ k : SpaceIndex,
        (if k = (8 : SpaceIndex) then (16 : ℝ) / 784 else 61 / 784) * (X (k,A))^2 := by
  have hsum :
      (∑ t : Fin 4, originalHardyY M (planeLeft t) (planeRight t) X A) =
        ∑ p : PlaneAxisLabel, labelCoeff (fun k => X (k,A)) p •
          OAI.BFSSGamma.word M.gamma (labelSupport p) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    exact (originalHardyY_plane_label_sum M t X A).symm
  rw [hsum, word_sum_frobenius M labelSupport _ labelSupport_injective labelSupport_card_le,
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  exact labelCoeff_axis_sum (fun k => X (k,A)) k

#print axioms labelSupport_injective
#print axioms labelSupport_card_le
#print axioms word_sum_frobenius
#print axioms originalHardyY_plane_label_sum
#print axioms labelCoeff_axis_sum
#print axioms originalHardyY_fourPlane_frobenius
end
end FCP.BFSSP3AuxHardyG16FrobeniusRefolding
