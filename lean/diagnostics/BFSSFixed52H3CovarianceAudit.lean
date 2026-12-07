import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52H3Covariance
import diagnostics.BFSSFixed52YukawaCovarianceAudit

/-! Bind ordered H3 covariance to the exact original plane unitary and frozen seed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open scoped BigOperators Matrix Matrix.Norms.Operator

attribute [local irreducible] pairedAlgebraData originalTrialK

private theorem h3_restrict_conjugation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (U : V ≃L[ℂ] V) (K : V →L[ℂ] V) :
    (U.restrictScalars ℝ).conjContinuousAlgEquiv (K.restrictScalars ℝ) =
      (U.conjContinuousAlgEquiv K).restrictScalars ℝ := by
  ext v
  rfl

private theorem h3_eval_conjugation_at_fixed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : V ≃L[ℝ] V) (v : V) (hv : U v = v) (K L : V →L[ℝ] V)
    (h : U.conjContinuousAlgEquiv K = L) :
    U (K v) = L v := by
  have e : U (K (U.symm (U v))) = L (U v) :=
    congrArg (fun T : V →L[ℝ] V => T (U v)) h
  rw [ContinuousLinearEquiv.symm_apply_apply, hv] at e
  exact e

private theorem h3_restrict_real_sum {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Fintype ι] (w : ι → ℝ) (K : ι → (V →L[ℂ] V)) :
    (∑ k : ι, w k • K k).restrictScalars ℝ =
      ∑ k : ι, w k • (K k).restrictScalars ℝ := by
  let D := ContinuousLinearMap.restrictScalarsₗ ℂ V V ℝ ℝ
  change D (∑ k : ι, w k • K k) = _
  rw [map_sum D]
  exact Finset.sum_congr rfl (fun k _ => map_smul D (w k) (K k))

/-- The original H3 core transforms pointwise if the literal seed is fixed. -/
theorem original_fixed52_h3_core_plane_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (X : Boson 2) (p : ℕ)
    (hseed : (planeUnitary pairedAlgebraData i t : Op) originalFixed52Seed = originalFixed52Seed) :
    let U := (planeUnitary pairedAlgebraData i t : Op)
    let Y := orbitalPlaneIsometry i t X
    U (originalTrialCore pairedAlgebraData originalFixed52Seed .H3 p Y) =
      originalTrialCore pairedAlgebraData originalFixed52Seed .H3 p X := by
  let U := planeUnitary pairedAlgebraData i t
  let E := (Unitary.linearIsometryEquiv U).toContinuousLinearEquiv
  let ER := E.restrictScalars ℝ
  let C := ER.conjContinuousAlgEquiv.toAlgEquiv
  let O := realSpatialPlaneRotation i t
  let x := trialCoordinates X
  let y := trialCoordinates (orbitalPlaneIsometry i t X)
  let K (a : TrialColor) (j : SpaceIndex) := (originalTrialK pairedAlgebraData a j).restrictScalars ℝ
  have hxy : SpatialCoordinates O x y := fun j a => orbitalPlaneIsometry_apply i t X j a
  have hO : O * O.transpose = 1 := (realSpatialPlaneRotation_orthogonal i t).2
  have hK (a : TrialColor) (j : SpaceIndex) : C (K a j) = ∑ k, O k j • K a k := by
    change ER.conjContinuousAlgEquiv ((originalTrialK pairedAlgebraData a j).restrictScalars ℝ) = _
    rw [h3_restrict_conjugation]
    have h := original_yukawa_plane_covariance i hi t a j
    change (Unitary.conjStarAlgAut ℂ Op U) (originalTrialK pairedAlgebraData a j) = _ at h
    have e : E.conjContinuousAlgEquiv (originalTrialK pairedAlgebraData a j) =
        ∑ k : SpaceIndex, O k j • originalTrialK pairedAlgebraData a k := h
    rw [e]
    exact h3_restrict_real_sum (fun k => O k j) (originalTrialK pairedAlgebraData a)
  have hH3 := h3Family_spatial_transport C K hO hxy hK p
  have hv : ER originalFixed52Seed = originalFixed52Seed := hseed
  exact h3_eval_conjugation_at_fixed ER _ hv _ _ hH3

#print axioms original_fixed52_h3_core_plane_covariance

end
end FCP.BFSSFixed52Independent
