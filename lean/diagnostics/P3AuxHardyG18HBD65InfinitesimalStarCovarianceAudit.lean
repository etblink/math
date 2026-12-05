import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD65InfinitesimalStarCovariance

/-! Independent literal paired (0,8) infinitesimal column identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD65Independent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18C
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD24
open FCP.BFSSP3AuxHardyG18HBD31
open FCP.BFSSP3AuxHardyG18HBD44 FCP.BFSSP3AuxHardyG18HBD45
open FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD63
open FCP.BFSSP3AuxHardyG18HBD65
open FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant
open scoped BigOperators Matrix.Norms.Operator

theorem original_star_zero_column (η : SpinIndex → SmoothCore 2)
    (hc : PairedSmoothColumnIntertwines η) (a : SpinIndex) (X : Boson 2) :
    originalColorQuadratic
      (Matrix.of fun b d => pairedAlgebraData.sourceSpinPlaneGenerator 0 8 b d / 2)
      (η a X) +
      fderiv ℝ (η a : Boson 2 → Fermion 2) X (orbitalVelocity 0 X) =
      ∑ b : SpinIndex,
        (↑(pairedAlgebraData.sourceSpinPlaneGenerator 0 8 b a) : ℂ) • η b X := by
  rw [← pairedPlaneK_eq_colorQuadratic]
  exact pairedInfinitesimalStarColumn η hc (⟨0, by decide⟩ : RotationIndex) a X

#print axioms original_star_zero_column
end
end FCP.BFSSP3AuxHardyG18HBD65Independent
