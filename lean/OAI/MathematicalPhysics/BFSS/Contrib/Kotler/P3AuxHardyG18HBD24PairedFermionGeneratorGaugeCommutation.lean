import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD4PairedThetaConjugation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSBIL0COriginalFockQuadraticGaugeInvariant
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG4JExactGaugeDataAssemblyProbe

/-! The literal plane generator is the color-contracted quadratic on the paired source. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD24
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD4
open FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3M4LB1SOriginalSource48SkewMatrixFockBivector
open FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant
open scoped BigOperators

private theorem sum_paired_labels {R : Type*} [AddCommMonoid R]
    (f : Source48Label → R) :
    (∑ p : Source48Label, f p) =
      ∑ a : SpinIndex, ∑ A : ColorIndex 2, f (pairedLabelEquiv (a, A)) := by
  calc
    _ = ∑ p : SpinIndex × ColorIndex 2, f (pairedLabelEquiv p) :=
      (Equiv.sum_comp pairedLabelEquiv f).symm
    _ = _ := by rw [Fintype.sum_prod_type]

set_option maxRecDepth 4096 in
private theorem normalized_quadratic_term (r : ℝ) (x y : Op) :
    (r / 4 : ℝ) • (((↑(Real.sqrt 2) : ℂ) • x) * ((↑(Real.sqrt 2) : ℂ) • y)) =
      ((r / 2 : ℝ) : ℂ) • (x * y) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc : (↑(Real.sqrt 2) : ℂ) * (↑(Real.sqrt 2) : ℂ) = 2 := by
    exact_mod_cast hs
  have hprod :
      ((↑(Real.sqrt 2) : ℂ) • x) * ((↑(Real.sqrt 2) : ℂ) • y) =
        (2 : ℂ) • (x * y) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hc]
  have hr : (r / 4 : ℝ) * 2 = r / 2 := by ring
  have hscale : ((r / 4 : ℝ) : ℂ) * 2 = ((r / 2 : ℝ) : ℂ) := by
    exact_mod_cast hr
  rw [hprod, FCP.BFSSS1V52L9E5B0.originalFockOperator_real_smul_eq_complex_smul,
    smul_smul, hscale]

attribute [local irreducible] sourceNormalizedGamma

set_option maxRecDepth 4096 in
theorem pairedPlaneK_eq_colorQuadratic (i : SpaceIndex) :
    planeK pairedAlgebraData i =
      originalColorQuadratic
        (Matrix.of fun a b => pairedAlgebraData.sourceSpinPlaneGenerator i 8 a b / 2) := by
  let term (p q : Source48Label) : Op :=
    (planeMatrix pairedAlgebraData i p q / 4 : ℝ) •
      (sourceNormalizedGamma p * sourceNormalizedGamma q)
  change (∑ p : Source48Label, ∑ q : Source48Label, term p q) = _
  rw [sum_paired_labels (fun p => ∑ q : Source48Label, term p q)]
  unfold originalColorQuadratic
  apply Finset.sum_congr rfl
  intro a _
  calc
    (∑ A : ColorIndex 2, ∑ q : Source48Label, term (pairedLabelEquiv (a, A)) q) =
        ∑ A : ColorIndex 2, ∑ b : SpinIndex, ∑ B : ColorIndex 2,
          term (pairedLabelEquiv (a, A)) (pairedLabelEquiv (b, B)) := by
      apply Finset.sum_congr rfl
      intro A _
      exact sum_paired_labels (term (pairedLabelEquiv (a, A)))
    _ = ∑ b : SpinIndex, ∑ A : ColorIndex 2, ∑ B : ColorIndex 2,
          term (pairedLabelEquiv (a, A)) (pairedLabelEquiv (b, B)) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      change (∑ A : ColorIndex 2, ∑ B : ColorIndex 2,
          term (pairedLabelEquiv (a, A)) (pairedLabelEquiv (b, B))) =
        ((pairedAlgebraData.sourceSpinPlaneGenerator i 8 a b / 2 : ℝ) : ℂ) •
          (∑ A : ColorIndex 2, pairedTheta a A * pairedTheta b A)
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro A _
      calc
        (∑ B : ColorIndex 2, term (pairedLabelEquiv (a, A)) (pairedLabelEquiv (b, B))) =
            term (pairedLabelEquiv (a, A)) (pairedLabelEquiv (b, A)) := by
          apply Finset.sum_eq_single_of_mem A (Finset.mem_univ A)
          intro B _ hBA
          dsimp only [term]
          rw [planeMatrix_paired_entry, ite_eq_right (Ne.symm hBA), zero_div]
          rw [FCP.BFSSS1V52L9E5B0.originalFockOperator_real_smul_eq_complex_smul]
          exact zero_smul ℂ
            ((sourceNormalizedGamma (pairedLabelEquiv (a, A)) *
              sourceNormalizedGamma (pairedLabelEquiv (b, B))) : Op)
        _ = _ := by
          simp only [term, planeMatrix_paired_entry, normalized_paired_theta,
            pairedAlgebraData_theta]
          exact normalized_quadratic_term _ _ _

attribute [local irreducible] planeK originalColorQuadratic

set_option maxRecDepth 4096 in
theorem pairedPlaneK_gauge_commutes (i : SpaceIndex) (g : GaugeGroup 2) (v : Fermion 2) :
    pairedGaugeData.fermion g (planeK pairedAlgebraData i v) =
      planeK pairedAlgebraData i (pairedGaugeData.fermion g v) := by
  rw [pairedGaugeData_fermion_exact, pairedPlaneK_eq_colorQuadratic]
  exact originalColorQuadratic_gauge_commutes g _ v

#print axioms pairedPlaneK_eq_colorQuadratic
#print axioms pairedPlaneK_gauge_commutes
end
end FCP.BFSSP3AuxHardyG18HBD24
