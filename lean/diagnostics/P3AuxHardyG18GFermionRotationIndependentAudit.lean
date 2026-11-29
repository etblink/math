import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18GFermionRotation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxR0AOriginalRadialScalar

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18GIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18B FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18D
open FCP.BFSSP3AuxHardyG18E FCP.BFSSP3AuxHardyG18F FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxR0AOriginalRadialScalar FCP.BFSSP3AuxHardyG17TauMoment
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open MeasureTheory
open scoped BigOperators

/-- All three rotation families are now specified on the original
carriers. Actual column intertwining and weighted integrability
are still required; no finite covariance is silently assumed. -/
theorem pairedRegulatedFermionRotationAudit (ε : ℝ)
    (η : SpinIndex → Boson 2 → Fermion 2) (v : SpinIndex → ℂ) :
    let w : Boson 2 → ℝ := fun X => (originalRadialWeight ε X ^ 2)⁻¹ ^ 2
    (∀ k : SpaceIndex, ∀ a b : SpinIndex, Integrable (momentEntry w η k a b)) →
    (∀ k : SpaceIndex,
      Integrable (fun X => w X * axisSquare k X * ‖momentColumn η v X‖ ^ 2)) →
    Integrable (fun X => w X * ‖X‖ ^ 2 * ‖momentColumn η v X‖ ^ 2) →
    (∀ i a X, halfFiber pairedAlgebraData i (η a (halfSpatial i X)) =
      momentColumn η (fun b => halfSpin pairedAlgebraData i b a) X) →
    (∀ k a X, quarterFiber pairedAlgebraData k (η a (quarterSpatial k X)) =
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
      (momentMatrix_covariance w η 8 8 (halfSpatial i) (halfFiber pairedAlgebraData i)
        (halfSpin pairedAlgebraData i) (hi 8) (hw (halfSpatial i))
        (halfSpatial_axisSquare i 8) (hhi i)) (halfSpin_unitary pairedAlgebraData i)
  have he (k : SpaceIndex) :
      momentMatrix w η k = (quarterSpin pairedAlgebraData k).conjTranspose *
        momentMatrix w η 8 * quarterSpin pairedAlgebraData k := by
    simpa only [mul_assoc] using
      momentMatrix_covariance w η 8 k (quarterSpatial k) (quarterFiber pairedAlgebraData k)
        (quarterSpin pairedAlgebraData k) (hi 8) (hw (quarterSpatial k))
        (quarterSpatial_axisSquare k) (hqi k)
  have hiso := ninth_moment_of_compression pairedAlgebraData w η
    (fun k => (quarterSpin pairedAlgebraData k).conjTranspose)
    (quarterSpin pairedAlgebraData) v hi hd hc (quarterSpin_unitary pairedAlgebraData) he
  exact originalHardyTau_weighted_integral pairedAlgebraData w (momentColumn η v)
    hr (hd 8) hiso

#print axioms pairedRegulatedFermionRotationAudit
end
end FCP.BFSSP3AuxHardyG18GIndependent
