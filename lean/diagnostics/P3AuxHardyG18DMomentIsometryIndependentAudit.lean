import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18DMomentIsometryCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxR0AOriginalRadialScalar

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18DIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18B FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18D
open FCP.BFSSP3AuxR0AOriginalRadialScalar
open FCP.BFSSP3AuxHardyG17TauMoment
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open MeasureTheory
open scoped BigOperators

abbrev halfMatrix (i : SpaceIndex) : CMat :=
  (pairedAlgebraData.gamma i * pairedAlgebraData.gamma 8).map Complex.ofReal

/-- Original regulated tau coefficient from pointwise covariance under
the indicated half and quarter turns. No integrated matrix covariance
is an assumption; actual flow construction remains a separate task. -/
theorem pairedRegulatedMomentIsometryAudit (ε : ℝ)
    (η : SpinIndex → Boson 2 → Fermion 2) (v : SpinIndex → ℂ)
    (Rh Rq : SpaceIndex → (Boson 2 ≃ₗᵢ[ℝ] Boson 2))
    (Uh Uq : SpaceIndex → (Fermion 2 ≃ₗᵢ[ℂ] Fermion 2))
    (S : SpaceIndex → CMat) :
    let w : Boson 2 → ℝ := fun X => (originalRadialWeight ε X ^ 2)⁻¹ ^ 2
    (∀ k : SpaceIndex, ∀ a b : SpinIndex, Integrable (momentEntry w η k a b)) →
    (∀ k : SpaceIndex,
      Integrable (fun X => w X * axisSquare k X * ‖momentColumn η v X‖ ^ 2)) →
    Integrable (fun X => w X * ‖X‖ ^ 2 * ‖momentColumn η v X‖ ^ 2) →
    (∀ i, halfMatrix i * (halfMatrix i).conjTranspose = 1) →
    (∀ i X, axisSquare 8 (Rh i X) = axisSquare 8 X) →
    (∀ i a X, Uh i (η a (Rh i X)) = momentColumn η (fun b => halfMatrix i b a) X) →
    (∀ k, (S k).conjTranspose * S k = 1) →
    (∀ k X, axisSquare k (Rq k X) = axisSquare 8 X) →
    (∀ k a X, Uq k (η a (Rq k X)) = momentColumn η (fun b => S k b a) X) →
    (∫ X, w X * (∑ α : SpinIndex,
      ‖(∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) α X)
        (momentColumn η v X)‖ ^ 2)) =
      (1 / 28 : ℝ) * ∫ X, w X * ‖X‖ ^ 2 * ‖momentColumn η v X‖ ^ 2 := by
  intro w hi hd hr hhu hha hhi hqu hqa hqi
  have hw (R : Boson 2 ≃ₗᵢ[ℝ] Boson 2) (X : Boson 2) : w (R X) = w X := by
    simp only [w, originalRadialWeight_sq, R.norm_map]
  have hc (i : SpaceIndex) :
      momentMatrix w η 8 * halfMatrix i = halfMatrix i * momentMatrix w η 8 :=
    commutes_of_conjugation _ _
      (momentMatrix_covariance w η 8 8 (Rh i) (Uh i) (halfMatrix i)
        (hi 8) (hw (Rh i)) (hha i) (hhi i)) (hhu i)
  have he (k : SpaceIndex) :
      momentMatrix w η k = (S k).conjTranspose * momentMatrix w η 8 * S k := by
    simpa only [mul_assoc] using
      momentMatrix_covariance w η 8 k (Rq k) (Uq k) (S k)
        (hi 8) (hw (Rq k)) (hqa k) (hqi k)
  have hiso := ninth_moment_of_compression pairedAlgebraData w η
    (fun k => (S k).conjTranspose) S v hi hd hc hqu he
  exact originalHardyTau_weighted_integral pairedAlgebraData w (momentColumn η v)
    hr (hd 8) hiso

#print axioms pairedRegulatedMomentIsometryAudit
end
end FCP.BFSSP3AuxHardyG18DIndependent
