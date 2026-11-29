import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18FSpinRotation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxR0AOriginalRadialScalar

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18FIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18B FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18D
open FCP.BFSSP3AuxHardyG18E FCP.BFSSP3AuxHardyG18F FCP.BFSSP3AuxR0AOriginalRadialScalar
open FCP.BFSSP3AuxHardyG17TauMoment
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open MeasureTheory
open scoped BigOperators

/-- Only fiber isometries, pointwise intertwining and integrability remain
as hypotheses of this original regulated moment adapter. -/
theorem pairedRegulatedSpinRotationAudit (ε : ℝ)
    (η : SpinIndex → Boson 2 → Fermion 2) (v : SpinIndex → ℂ)
    (Uh Uq : SpaceIndex → (Fermion 2 ≃ₗᵢ[ℂ] Fermion 2)) :
    let w : Boson 2 → ℝ := fun X => (originalRadialWeight ε X ^ 2)⁻¹ ^ 2
    (∀ k : SpaceIndex, ∀ a b : SpinIndex, Integrable (momentEntry w η k a b)) →
    (∀ k : SpaceIndex,
      Integrable (fun X => w X * axisSquare k X * ‖momentColumn η v X‖ ^ 2)) →
    Integrable (fun X => w X * ‖X‖ ^ 2 * ‖momentColumn η v X‖ ^ 2) →
    (∀ i a X, Uh i (η a (halfSpatial i X)) =
      momentColumn η (fun b => halfSpin pairedAlgebraData i b a) X) →
    (∀ k a X, Uq k (η a (quarterSpatial k X)) =
      momentColumn η (fun b => quarterSpin pairedAlgebraData k b a) X) →
    (∫ X, w X * (∑ α : SpinIndex,
      ‖(∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) α X)
        (momentColumn η v X)‖ ^ 2)) =
      (1 / 28 : ℝ) * ∫ X, w X * ‖X‖ ^ 2 * ‖momentColumn η v X‖ ^ 2 := by
  intro w hi hd hr hhi hqi
  have hw (R : Boson 2 ≃ₗᵢ[ℝ] Boson 2) (X : Boson 2) : w (R X) = w X := by
    simp only [w, originalRadialWeight_sq, R.norm_map]
  have hc (i : SpaceIndex) :
      momentMatrix w η 8 * halfSpin pairedAlgebraData i =
        halfSpin pairedAlgebraData i * momentMatrix w η 8 :=
    commutes_of_conjugation _ _
      (momentMatrix_covariance w η 8 8 (halfSpatial i) (Uh i) (halfSpin pairedAlgebraData i)
        (hi 8) (hw (halfSpatial i)) (halfSpatial_axisSquare i 8) (hhi i))
      (halfSpin_unitary pairedAlgebraData i)
  have he (k : SpaceIndex) :
      momentMatrix w η k = (quarterSpin pairedAlgebraData k).conjTranspose *
        momentMatrix w η 8 * quarterSpin pairedAlgebraData k := by
    simpa only [mul_assoc] using
      momentMatrix_covariance w η 8 k (quarterSpatial k) (Uq k) (quarterSpin pairedAlgebraData k)
        (hi 8) (hw (quarterSpatial k)) (quarterSpatial_axisSquare k) (hqi k)
  have hiso := ninth_moment_of_compression pairedAlgebraData w η
    (fun k => (quarterSpin pairedAlgebraData k).conjTranspose)
    (quarterSpin pairedAlgebraData) v hi hd hc (quarterSpin_unitary pairedAlgebraData) he
  exact originalHardyTau_weighted_integral pairedAlgebraData w (momentColumn η v)
    hr (hd 8) hiso

#print axioms pairedRegulatedSpinRotationAudit
end
end FCP.BFSSP3AuxHardyG18FIndependent
