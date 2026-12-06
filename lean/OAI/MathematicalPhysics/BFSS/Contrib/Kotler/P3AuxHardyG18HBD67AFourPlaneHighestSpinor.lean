import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG16FourPlaneIncidenceDiagnostic
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe
import OAI.MathematicalPhysics.BFSS.SpinPlaneCovariance

/-! An exact common positive-weight spinor for the four original paired planes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD67A
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2Full FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open scoped BigOperators Matrix

private def integralGamma (a : SpaceIndex) :
    {G : Matrix SpinIndex SpinIndex ℤ // G.map (Int.castRingHom ℝ) = FCP.BFSSGamma9.gamma a} := by
  unfold FCP.BFSSGamma9.gamma
  exact ⟨_, rfl⟩

private def integralPlane (t : Fin 4) : Matrix SpinIndex SpinIndex ℤ :=
  (integralGamma (planeLeft t)).val * (integralGamma (planeRight t)).val

private def highestRe : SpinIndex → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, 1]
private def highestIm : SpinIndex → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0]

/-- A primitive Gaussian-integer column of the positive joint weight projector. -/
def fourPlaneHighestSpinor (a : SpinIndex) : ℂ :=
  (highestRe a : ℂ) + (highestIm a : ℂ) * Complex.I

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private theorem integralPlane_action : ∀ (t : Fin 4) (a : SpinIndex),
    (integralPlane t *ᵥ highestRe) a = -highestIm a ∧
      (integralPlane t *ᵥ highestIm) a = highestRe a := by
  decide

private theorem integralPlane_map (t : Fin 4) :
    (integralPlane t).map (Int.castRingHom ℂ) =
      (pairedAlgebraData.gamma (planeLeft t) * pairedAlgebraData.gamma (planeRight t)).map Complex.ofReal := by
  let f : Matrix SpinIndex SpinIndex ℤ →+* GammaMatrix := (Int.castRingHom ℝ).mapMatrix
  have hGamma (k : SpaceIndex) : f (integralGamma k).val = pairedAlgebraData.gamma k := by
    rw [pairedAlgebraData_gamma, concreteAlgebraData_gamma]
    exact (integralGamma k).property
  rw [← hGamma (planeLeft t), ← hGamma (planeRight t), ← map_mul f]
  apply Matrix.ext
  intro a b
  change ((integralPlane t a b : ℤ) : ℂ) = (↑((integralPlane t a b : ℤ) : ℝ) : ℂ)
  exact (Complex.ofReal_intCast _).symm

private theorem integralPlane_complex_action (t : Fin 4) :
    (integralPlane t).map (Int.castRingHom ℂ) *ᵥ fourPlaneHighestSpinor =
      Complex.I • fourPlaneHighestSpinor := by
  funext a
  have hre : (∑ b : SpinIndex, (integralPlane t a b : ℂ) * (highestRe b : ℂ)) =
      -(highestIm a : ℂ) := by
    have h := (integralPlane_action t a).1
    change (∑ b : SpinIndex, integralPlane t a b * highestRe b) = -highestIm a at h
    exact_mod_cast h
  have him : (∑ b : SpinIndex, (integralPlane t a b : ℂ) * (highestIm b : ℂ)) =
      (highestRe a : ℂ) := by
    have h := (integralPlane_action t a).2
    change (∑ b : SpinIndex, integralPlane t a b * highestIm b) = highestRe a at h
    exact_mod_cast h
  change (∑ b : SpinIndex, (integralPlane t a b : ℂ) *
      ((highestRe b : ℂ) + (highestIm b : ℂ) * Complex.I)) =
    Complex.I * ((highestRe a : ℂ) + (highestIm a : ℂ) * Complex.I)
  calc
    _ = (∑ b : SpinIndex, (integralPlane t a b : ℂ) * (highestRe b : ℂ)) +
        (∑ b : SpinIndex, (integralPlane t a b : ℂ) * (highestIm b : ℂ)) * Complex.I := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [hre, him]
      linear_combination -(highestIm a : ℂ) * Complex.I_sq

theorem pairedPlaneHighestSpinor_eigen (t : Fin 4) :
    (pairedAlgebraData.sourceSpinPlaneGenerator (planeLeft t) (planeRight t)).map Complex.ofReal *ᵥ
      fourPlaneHighestSpinor = ((1 / 2 : ℂ) * Complex.I) • fourPlaneHighestSpinor := by
  have hne : planeLeft t ≠ planeRight t := by
    intro h
    have h' : 2 * t.val = 2 * t.val + 1 := congrArg Fin.val h
    omega
  have hscale :
      (pairedAlgebraData.sourceSpinPlaneGenerator (planeLeft t) (planeRight t)).map Complex.ofReal =
        (1 / 2 : ℂ) • (integralPlane t).map (Int.castRingHom ℂ) := by
    rw [sourceSpinPlaneGenerator, pairedAlgebraData.sourceGammaTwo_eq_mul _ _ hne, integralPlane_map]
    apply Matrix.ext
    intro a b
    change (↑((1 / 2 : ℝ) *
        (pairedAlgebraData.gamma (planeLeft t) * pairedAlgebraData.gamma (planeRight t)) a b) : ℂ) =
      (1 / 2 : ℂ) * (↑((pairedAlgebraData.gamma (planeLeft t) * pairedAlgebraData.gamma (planeRight t)) a b) : ℂ)
    push_cast
    rfl
  rw [hscale, Matrix.smul_mulVec, integralPlane_complex_action, smul_smul]

#print axioms pairedPlaneHighestSpinor_eigen

theorem pairedFourPlaneHighestSpinor_weight :
    (∑ t : Fin 4, (-Complex.I) •
      ((pairedAlgebraData.sourceSpinPlaneGenerator (planeLeft t) (planeRight t)).map Complex.ofReal *ᵥ
        fourPlaneHighestSpinor)) = (2 : ℂ) • fourPlaneHighestSpinor := by
  simp only [pairedPlaneHighestSpinor_eigen, smul_smul, ← Finset.sum_smul]
  have h : -Complex.I * ((1 / 2 : ℂ) * Complex.I) = (1 / 2 : ℂ) := by
    linear_combination -(1 / 2 : ℂ) * Complex.I_sq
  rw [h]
  suffices (∑ _ : Fin 4, (1 / 2 : ℂ)) = 2 by rw [this]
  norm_num

#print axioms pairedFourPlaneHighestSpinor_weight

theorem fourPlaneHighestSpinor_coord_eight : fourPlaneHighestSpinor 8 = 1 := by
  norm_num [fourPlaneHighestSpinor, highestRe, highestIm]

#print axioms fourPlaneHighestSpinor_coord_eight
end
end FCP.BFSSP3AuxHardyG18HBD67A
