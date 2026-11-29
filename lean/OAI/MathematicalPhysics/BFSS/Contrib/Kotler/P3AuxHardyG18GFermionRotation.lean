import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18FSpinRotation
import OAI.MathematicalPhysics.BFSS.SpinPlaneCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3M4LB1C1OriginalSource48SkewKMajoranaCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

/-! G18G: original source 48-label skew coefficient and its actual
Fermion 2 exponentiated isometry. Finite charge-column intertwining
is not assumed to follow merely from constructing the isometry. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18G
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3M4LB1SOriginalSource48SkewMatrixFockBivector
open FCP.BFSSP3M4LB1C1OriginalSource48SkewKMajoranaCovariance
open scoped BigOperators

abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- Repeat the actual source spin generator on each color, using the
original pairedLabelEquiv, not the older arbitrary Fintype ordering. -/
def planeMatrix (M : AlgebraData 2) (i : SpaceIndex) :
    Matrix Source48Label Source48Label ℝ :=
  Matrix.of fun p q =>
    if (pairedLabelEquiv.symm p).2 = (pairedLabelEquiv.symm q).2 then
      M.sourceSpinPlaneGenerator i 8
        (pairedLabelEquiv.symm p).1 (pairedLabelEquiv.symm q).1
    else 0

theorem planeMatrix_paired_entry (M : AlgebraData 2) (i : SpaceIndex)
    (a b : SpinIndex) (A B : ColorIndex 2) :
    planeMatrix M i (pairedLabelEquiv (a, A)) (pairedLabelEquiv (b, B)) =
      if A = B then M.sourceSpinPlaneGenerator i 8 a b else 0 := by
  simp [planeMatrix]

private theorem planeMatrix_skew (M : AlgebraData 2) (i : SpaceIndex)
    (p q : Source48Label) :
    planeMatrix M i p q = -(planeMatrix M i q p) := by
  let a := pairedLabelEquiv.symm p
  let b := pairedLabelEquiv.symm q
  change (if a.2 = b.2 then M.sourceSpinPlaneGenerator i 8 a.1 b.1 else 0) =
    -(if b.2 = a.2 then M.sourceSpinPlaneGenerator i 8 b.1 a.1 else 0)
  by_cases h : a.2 = b.2
  · have hs : M.sourceSpinPlaneGenerator i 8 a.1 b.1 =
        -(M.sourceSpinPlaneGenerator i 8 b.1 a.1) := by
      have he := congrArg (fun T : GammaMatrix => T b.1 a.1)
        (M.sourceSpinPlaneGenerator_skew i 8)
      exact he
    simpa only [ite_eq_left h, ite_eq_left h.symm] using hs
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), neg_zero]

def planeK (M : AlgebraData 2) (i : SpaceIndex) : Op :=
  originalSource48BivectorK (planeMatrix M i)

theorem planeK_skew (M : AlgebraData 2) (i : SpaceIndex) :
    star (planeK M i) = -(planeK M i) :=
  originalSource48BivectorK_skewAdjoint (planeMatrix M i) (planeMatrix_skew M i)

/-- Retain the literal LB1C1 column orientation on original labels. -/
theorem planeK_commutator (M : AlgebraData 2) (i : SpaceIndex) (q : Source48Label) :
    planeK M i * sourceNormalizedGamma q - sourceNormalizedGamma q * planeK M i =
      ∑ p : Source48Label, (planeMatrix M i p q : ℝ) • sourceNormalizedGamma p :=
  originalSource48BivectorK_skew_commutator_gamma (planeMatrix M i)
    (planeMatrix_skew M i) q

/-- Invoke the native CLM completeness instance on an abstract complete
normed space, without searching for completeness on a concrete carrier. -/
private theorem completeOp (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] :
    CompleteSpace (H →L[ℂ] H) :=
  ContinuousLinearMap.instCompleteSpace

/-- Supply the native PiLp completeness proof explicitly at symbolic dimension. -/
private theorem euclideanOp_complete (n : ℕ) :
    CompleteSpace (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  let : CompleteSpace (EuclideanSpace ℂ (Fin n)) :=
    PiLp.completeSpace 2 (fun _ : Fin n => ℂ)
  exact completeOp (EuclideanSpace ℂ (Fin n))

/-- Exponentiate the same bounded skew Fock generator at real angle t.
The scalar is embedded in complex scalars to use the native StarModule. -/
def planeUnitary (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) : unitary Op :=
  ⟨NormedSpace.exp ((t : ℂ) • planeK M i), by
    let +nondep : NormedAlgebra ℚ Op := NormedAlgebra.restrictScalars ℚ ℂ Op
    let : CompleteSpace Op := euclideanOp_complete (2 ^ (8 * colorDim 2))
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    apply skewAdjoint.mem_iff.mpr
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, planeK_skew, smul_neg]⟩

def planeFiber (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) :
    Fermion 2 ≃ₗᵢ[ℂ] Fermion 2 :=
  Unitary.linearIsometryEquiv (planeUnitary M i t)

theorem planeFiber_apply (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) (v : Fermion 2) :
    planeFiber M i t v = (NormedSpace.exp ((t : ℂ) • planeK M i)) v := rfl

def halfFiber (M : AlgebraData 2) (i : SpaceIndex) : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2 :=
  planeFiber M i Real.pi

def quarterFiber (M : AlgebraData 2) (i : SpaceIndex) : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2 :=
  planeFiber M i (Real.pi / 2)

#print axioms planeMatrix_paired_entry
#print axioms planeK_skew
#print axioms planeK_commutator
#print axioms planeFiber_apply
end
end FCP.BFSSP3AuxHardyG18G
