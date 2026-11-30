import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD5SourceGammaIntertwining
import Mathlib.Algebra.Ring.Semiconj

/-! The original gammaTwo coefficient under the same spin and spatial exponentials as D5. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD6
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD3 FCP.BFSSP3AuxHardyG18HBD5
open scoped BigOperators Matrix.Norms.Operator

/-- The literal half-commutator with the source real-to-complex coercion. -/
theorem complex_gammaTwo_eq (M : AlgebraData 2) (k j : SpaceIndex) :
    (M.gammaTwo k j).map Complex.ofReal =
      (↑(1 / 2 : ℝ) : ℂ) • (complexSourceGamma M k * complexSourceGamma M j -
        complexSourceGamma M j * complexSourceGamma M k) := by
  let f : GammaMatrix →+* SpinMatrix := Complex.ofRealHom.mapMatrix
  let C : GammaMatrix := M.gamma k * M.gamma j - M.gamma j * M.gamma k
  have hC : f C = complexSourceGamma M k * complexSourceGamma M j -
      complexSourceGamma M j * complexSourceGamma M k := by
    change f (M.gamma k * M.gamma j - M.gamma j * M.gamma k) =
      f (M.gamma k) * f (M.gamma j) - f (M.gamma j) * f (M.gamma k)
    rw [map_sub f, map_mul f (M.gamma k) (M.gamma j), map_mul f (M.gamma j) (M.gamma k)]
  change f ((1 / 2 : ℝ) • C) = _
  calc
    _ = (↑(1 / 2 : ℝ) : ℂ) • f C := by
      apply Matrix.ext
      intro a b
      change (↑((1 / 2 : ℝ) * C a b) : ℂ) =
        (↑(1 / 2 : ℝ) : ℂ) * (↑(C a b) : ℂ)
      exact Complex.ofReal_mul _ _
    _ = _ := congrArg (fun A : SpinMatrix => (↑(1 / 2 : ℝ) : ℂ) • A) hC

def rotatedGammaColumn (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) (k : SpaceIndex) :
    SpinMatrix :=
  ∑ l : SpaceIndex, NormedSpace.exp ((t : ℂ) • spatialPlaneGenerator i) l k •
    complexSourceGamma M l

set_option maxRecDepth 4096 in
theorem finite_source_gammaTwo_intertwining (M : AlgebraData 2) (i : SpaceIndex)
    (hi : i ≠ 8) (t : ℝ) (k j : SpaceIndex) :
    NormedSpace.exp (spinPlaneCoefficient M i t) * (M.gammaTwo k j).map Complex.ofReal =
      ((↑(1 / 2 : ℝ) : ℂ) • (rotatedGammaColumn M i t k * rotatedGammaColumn M i t j -
        rotatedGammaColumn M i t j * rotatedGammaColumn M i t k)) *
        NormedSpace.exp (spinPlaneCoefficient M i t) := by
  let S : SpinMatrix := NormedSpace.exp (spinPlaneCoefficient M i t)
  have hk : SemiconjBy S (complexSourceGamma M k) (rotatedGammaColumn M i t k) :=
    finite_source_gamma_intertwining M i hi t k
  have hj : SemiconjBy S (complexSourceGamma M j) (rotatedGammaColumn M i t j) :=
    finite_source_gamma_intertwining M i hi t j
  have h := (hk.mul_right hj).sub_right (hj.mul_right hk)
  change S * (M.gammaTwo k j).map Complex.ofReal =
    ((↑(1 / 2 : ℝ) : ℂ) • (rotatedGammaColumn M i t k * rotatedGammaColumn M i t j -
      rotatedGammaColumn M i t j * rotatedGammaColumn M i t k)) * S
  rw [complex_gammaTwo_eq, mul_smul_comm, smul_mul_assoc]
  exact congrArg (fun A : SpinMatrix => (↑(1 / 2 : ℝ) : ℂ) • A) h.eq

#print axioms complex_gammaTwo_eq
#print axioms finite_source_gammaTwo_intertwining
end
end FCP.BFSSP3AuxHardyG18HBD6
