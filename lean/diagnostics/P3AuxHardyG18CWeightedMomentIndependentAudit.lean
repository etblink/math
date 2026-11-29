import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18CWeightedMomentCompression
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxR0AOriginalRadialScalar

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18CIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18B FCP.BFSSP3AuxHardyG18C
open FCP.BFSSP3AuxR0AOriginalRadialScalar
open FCP.BFSSP3AuxHardyG17TauMoment
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open MeasureTheory
open scoped BigOperators

/-- The regulated original tau integral, from the explicit moment covariance premises. -/
theorem pairedRegulatedMomentCompressionAudit (ε : ℝ)
    (η : SpinIndex → Boson 2 → Fermion 2) (v : SpinIndex → ℂ)
    (S V : SpaceIndex → CMat) :
    let w : Boson 2 → ℝ := fun X => (originalRadialWeight ε X ^ 2)⁻¹ ^ 2
    (∀ k : SpaceIndex, ∀ a b : SpinIndex, Integrable (momentEntry w η k a b)) →
    (∀ k : SpaceIndex,
      Integrable (fun X => w X * axisSquare k X * ‖momentColumn η v X‖ ^ 2)) →
    Integrable (fun X => w X * ‖X‖ ^ 2 * ‖momentColumn η v X‖ ^ 2) →
    (∀ i : SpaceIndex,
      momentMatrix w η 8 * (pairedAlgebraData.gamma i * pairedAlgebraData.gamma 8).map Complex.ofReal =
        (pairedAlgebraData.gamma i * pairedAlgebraData.gamma 8).map Complex.ofReal * momentMatrix w η 8) →
    (∀ k : SpaceIndex, S k * V k = 1) →
    (∀ k : SpaceIndex, momentMatrix w η k = S k * momentMatrix w η 8 * V k) →
    (∫ X, w X * (∑ α : SpinIndex,
      ‖(∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) α X)
        (momentColumn η v X)‖ ^ 2)) =
      (1 / 28 : ℝ) * ∫ X, w X * ‖X‖ ^ 2 * ‖momentColumn η v X‖ ^ 2 := by
  intro w hi hd hr hc hu he
  have hiso := ninth_moment_of_compression pairedAlgebraData w η S V v hi hd hc hu he
  exact originalHardyTau_weighted_integral pairedAlgebraData w (momentColumn η v)
    hr (hd 8) hiso

#print axioms pairedRegulatedMomentCompressionAudit
end
end FCP.BFSSP3AuxHardyG18CIndependent
