import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD66CInfinitesimalNonStarCovariance

/-! The original `(0,1)` column with explicit orbital signs and paired Fock coefficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD66CIndependent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD46
open FCP.BFSSP3AuxHardyG18HBD66B FCP.BFSSP3AuxHardyG18HBD66C
open FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant
open scoped BigOperators

theorem original_zero_one_infinitesimal_column (η : SpinIndex → SmoothCore 2)
    (hc : PairedSmoothColumnIntertwines η) (a : SpinIndex) (X : Boson 2) :
    originalColorQuadratic (Matrix.of fun b c =>
        pairedAlgebraData.sourceSpinPlaneGenerator 0 1 b c / 2) (η a X) +
      fderiv ℝ (η a : Boson 2 → Fermion 2) X
        (WithLp.toLp 2 (fun p : SpaceIndex × ColorIndex 2 =>
          if p.1 = 0 then -X (1, p.2) else if p.1 = 1 then X (0, p.2) else 0)) =
      ∑ b : SpinIndex, (↑(pairedAlgebraData.sourceSpinPlaneGenerator 0 1 b a) : ℂ) • η b X := by
  simpa only [Complex.coe_smul, nonStarOrbitalVelocity] using
    pairedInfinitesimalNonStarColumn η hc 0 1 (by decide) (by decide) (by decide) a X

#print axioms original_zero_one_infinitesimal_column
end
end FCP.BFSSP3AuxHardyG18HBD66CIndependent
