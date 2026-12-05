import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD41RegulatedCutoffCorrection

/-! Qualify the literal cutoff and mass integrability premises separately. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60SourcePremises
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38
open FCP.BFSSP3AuxHardyG18HBD40 FCP.BFSSP3AuxHardyG18HBD41
open scoped BigOperators

private theorem weightedTau_apply (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) (f : SmoothCore 2) (x : Boson 2) :
    originalRegulatedWeightedTau M hε a f x =
      (regulatedHardyWeight ε x : ℂ) • originalFourPlaneTauCore M a f x := rfl

private theorem cutoffFiber_pair (Xi : Fermion 2 →L[ℂ] Fermion 2)
    (hXi : ∀ v w : Fermion 2, inner ℂ (Xi v) w = inner ℂ v (Xi w))
    (r : ℝ) (v w : Fermion 2) :
    inner ℂ v (((2 : ℂ) * Complex.I * (r : ℂ) ^ 2) • Xi w) =
      ((2 : ℂ) * Complex.I) * inner ℂ ((r : ℂ) • Xi v) ((r : ℂ) • w) := by
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hXi v w]
  ring

private theorem cutoffValue_pair (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) (x : Boson 2) :
    inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x) =
      ((2 : ℂ) * Complex.I) * (∑ a : SpinIndex, inner ℂ
        (originalRegulatedWeightedXi M hε a f x)
        (originalRegulatedWeightedTau M hε a f x)) := by
  unfold originalRegulatedCutoffCorrectionValue
  rw [Finset.smul_sum, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [originalRegulatedWeightedXi_apply M hε a f x, weightedTau_apply M hε a f x]
  have hXi (v w : Fermion 2) :
      inner ℂ (originalHardyXi M a x v) w = inner ℂ v (originalHardyXi M a x w) :=
    (M.cliffordLinear_selfAdjoint (M.principalCoefficients (Pi.single a 1) x)).isSymmetric v w
  exact cutoffFiber_pair (originalHardyXi M a x) hXi
    (regulatedHardyWeight ε x) (f x) (originalFourPlaneTauCore M a f x)

#check cutoffValue_pair

theorem originalRegulatedCutoff_inner_integrable (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 =>
      inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)) := by
  let pair (a : SpinIndex) (x : Boson 2) : ℂ :=
    inner ℂ (originalRegulatedWeightedXi M hε a f x)
      (originalRegulatedWeightedTau M hε a f x)
  have hpair (a : SpinIndex) : Integrable (pair a) :=
    coreInner_integrable (originalRegulatedWeightedXi M hε a f)
      (originalRegulatedWeightedTau M hε a f)
  have hsum : Integrable (fun x : Boson 2 => ∑ a : SpinIndex, pair a x) :=
    integrable_finsetSum Finset.univ (fun a _ => hpair a)
  have hweighted : Integrable (fun x : Boson 2 =>
      ((2 : ℂ) * Complex.I) * (∑ a : SpinIndex, pair a x)) :=
    hsum.const_mul ((2 : ℂ) * Complex.I)
  exact hweighted.congr
    (Filter.Eventually.of_forall (fun x => (cutoffValue_pair M hε f x).symm))

#print axioms originalRegulatedCutoff_inner_integrable

theorem originalRegulatedMass_integrable {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 => regulatedHardyWeight ε x * ‖f x‖ ^ 2) :=
  weighted_core_square_integrable (regulatedHardyWeight ε)
    (regulatedHardyWeight_contDiff hε).continuous f

#print axioms originalRegulatedMass_integrable

end
end FCP.BFSSP3AuxHardyG18HBD60SourcePremises
