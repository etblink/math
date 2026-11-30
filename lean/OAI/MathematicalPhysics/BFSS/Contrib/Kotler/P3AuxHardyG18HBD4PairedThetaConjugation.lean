import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD2OriginalMajoranaConjugation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD3SpinColorExponential

/-! The original paired theta column under the original plane unitary. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD4
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD1 FCP.BFSSP3AuxHardyG18HBD2
open FCP.BFSSP3AuxHardyG18HBD3
open scoped BigOperators

theorem normalized_paired_theta (a : SpinIndex) (A : ColorIndex 2) :
    sourceNormalizedGamma (pairedLabelEquiv (a, A)) =
      (↑(Real.sqrt 2) : ℂ) • pairedAlgebraData.theta a A := by
  change (↑(Real.sqrt 2) : ℂ) • pairedTheta a A =
    (↑(Real.sqrt 2) : ℂ) • pairedAlgebraData.theta a A
  rw [pairedAlgebraData_theta]

attribute [local irreducible] sourceNormalizedGamma planeK

private theorem remove_column_scale {R ι : Type*} [Ring R] [Algebra ℂ R] [Fintype ι]
    {c : ℂ} (hc : c ≠ 0) (U V x : R) (w : ι → ℂ) (g : ι → R)
    (h : U * (c • x) * V = ∑ a : ι, w a • (c • g a)) :
    U * x * V = ∑ a : ι, w a • g a := by
  have hscaled : c • (U * x * V) = c • (∑ a : ι, w a • g a) := calc
    _ = U * (c • x) * V := by rw [mul_smul_comm, smul_mul_assoc]
    _ = ∑ a : ι, w a • (c • g a) := h
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [smul_smul, mul_comm (w a) c]
  have he := congrArg (fun y : R => c⁻¹ • y) hscaled
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using he

set_option maxRecDepth 4096 in
private theorem plane_majorana_spin_column (i : SpaceIndex) (t : ℝ)
    (b : SpinIndex) (B : ColorIndex 2) :
    (planeUnitary pairedAlgebraData i t : Op) * sourceNormalizedGamma (pairedLabelEquiv (b, B)) *
        star (planeUnitary pairedAlgebraData i t : Op) =
      ∑ a : SpinIndex, NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) a b •
        sourceNormalizedGamma (pairedLabelEquiv (a, B)) := by
  let f : Source48Label → Op := fun p =>
    NormedSpace.exp (planeCoefficients pairedAlgebraData i t) p (pairedLabelEquiv (b, B)) •
      sourceNormalizedGamma p
  calc
    _ = ∑ p : Source48Label, f p :=
      plane_majorana_conjugation pairedAlgebraData i t (pairedLabelEquiv (b, B))
    _ = ∑ p : SpinIndex × ColorIndex 2, f (pairedLabelEquiv p) :=
      (Equiv.sum_comp pairedLabelEquiv f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      calc
        (∑ A : ColorIndex 2, f (pairedLabelEquiv (a, A))) = f (pairedLabelEquiv (a, B)) := by
          apply Finset.sum_eq_single_of_mem B (Finset.mem_univ B)
          intro A _ hAB
          dsimp only [f]
          rw [plane_exp_paired_entry, ite_eq_right hAB]
          exact zero_smul ℂ (sourceNormalizedGamma (pairedLabelEquiv (a, A)))
        _ = _ := by
          dsimp only [f]
          rw [plane_exp_paired_entry, ite_eq_left rfl]

set_option maxRecDepth 4096 in
set_option diagnostics true in
/-- The exact source column, with input spin b and unchanged color B. -/
theorem paired_theta_conjugation (i : SpaceIndex) (t : ℝ) (b : SpinIndex) (B : ColorIndex 2) :
    (planeUnitary pairedAlgebraData i t : Op) * pairedAlgebraData.theta b B *
        star (planeUnitary pairedAlgebraData i t : Op) =
      ∑ a : SpinIndex, NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) a b •
        pairedAlgebraData.theta a B := by
  have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hc : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast hsqrt
  refine remove_column_scale hc
    (planeUnitary pairedAlgebraData i t : Op) (star (planeUnitary pairedAlgebraData i t : Op))
    (pairedAlgebraData.theta b B)
    (fun a : SpinIndex => NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) a b)
    (fun a : SpinIndex => pairedAlgebraData.theta a B) ?_
  simpa only [normalized_paired_theta] using plane_majorana_spin_column i t b B

#print axioms normalized_paired_theta
#print axioms paired_theta_conjugation
end
end FCP.BFSSP3AuxHardyG18HBD4
