import diagnostics.BFSSFixed52SpatialScalarsAudit
import diagnostics.BFSSFixed52H3CovarianceAudit

/-! The exact original generating-plane convention and all frozen row families. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD8
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator

open private orbitalIsometry orbitalIsometry_plane from
  OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD32PairedRotationL2Action

attribute [local irreducible] pairedAlgebraData originalFixed52Seed originalTrialCore
attribute [local instance] pairedRotationAmbient_topologicalGroup

theorem original_fixed52_all_families_plane_of_seed_fixed (i : SpaceIndex) (hi : i ≠ 8)
    (t : ℝ) (X : Boson 2) (p : ℕ) (f : Family)
    (hseed : (planeUnitary pairedAlgebraData i t : Op) originalFixed52Seed = originalFixed52Seed) :
    (planeUnitary pairedAlgebraData i t : Op)
      (originalTrialCore pairedAlgebraData originalFixed52Seed f p (orbitalPlaneIsometry i t X)) =
      originalTrialCore pairedAlgebraData originalFixed52Seed f p X := by
  cases f with
  | S => exact (original_fixed52_low_cores_plane_covariance i hi t X p hseed).1
  | Phi => exact (original_fixed52_low_cores_plane_covariance i hi t X p hseed).2
  | H3 => exact original_fixed52_h3_core_plane_covariance i hi t X p hseed

#print axioms original_fixed52_all_families_plane_of_seed_fixed

theorem original_fixed52_core_covariance_of_seed_fixed
    (hseed : ∀ (i : SpaceIndex), i ≠ 8 → ∀ t : ℝ,
      (planeUnitary pairedAlgebraData i t : Op) originalFixed52Seed = originalFixed52Seed) :
    OriginalFixed52CoreRotationCovariant := by
  intro i t X r _
  change (planeUnitary pairedAlgebraData i.val t : Op)
    (originalTrialCore pairedAlgebraData originalFixed52Seed r.family r.power
      (orbitalIsometry (pairedRotationGenerator (i, t)).1 X)) =
    originalTrialCore pairedAlgebraData originalFixed52Seed r.family r.power X
  rw [orbitalIsometry_plane i t X]
  exact original_fixed52_all_families_plane_of_seed_fixed i.val i.property t X
    r.power r.family (hseed i.val i.property t)

#print axioms original_fixed52_core_covariance_of_seed_fixed

theorem normalized_fixed52_haar_of_seed_fixed
    (hseed : ∀ (i : SpaceIndex), i ≠ 8 → ∀ t : ℝ,
      (planeUnitary pairedAlgebraData i t : Op) originalFixed52Seed = originalFixed52Seed) :
    pairedRotationHaarProjection normalizedFixed52HilbertTrial = normalizedFixed52HilbertTrial :=
  normalized_fixed52_haar_of_core_covariance (original_fixed52_core_covariance_of_seed_fixed hseed)

#print axioms normalized_fixed52_haar_of_seed_fixed

end
end FCP.BFSSFixed52Independent
