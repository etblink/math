import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD11PairedSmoothCoreAction
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Operator.Extend

/-! The original paired plane action extended from the smooth core to the full Hilbert space. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD20
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2 coreToL2_inner coreToL2_dense)
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11

set_option maxRecDepth 4096 in
/-- The original fiber isometry and volume-preserving orbital action preserve the embedded pairing. -/
theorem pairedPlaneCoreAction_inner (i : SpaceIndex) (t : ℝ) (f g : SmoothCore 2) :
    inner ℂ (coreToL2 (pairedPlaneCoreAction i t f)) (coreToL2 (pairedPlaneCoreAction i t g)) =
      inner ℂ (coreToL2 f) (coreToL2 g) := by
  rw [coreToL2_inner, coreToL2_inner]
  let O : Boson 2 ≃ₗᵢ[ℝ] Boson 2 := orbitalPlaneIsometry i t
  let U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2 := planeFiber pairedAlgebraData i t
  let h : Boson 2 → ℂ := fun X => inner ℂ (f X) (g X)
  calc
    _ = ∫ X, h (O X) := by
      apply integral_congr_ae
      filter_upwards with X
      simp only [pairedPlaneCoreAction_apply]
      exact U.inner_map_map (f (O X)) (g (O X))
    _ = ∫ X, h X :=
      O.measurePreserving.integral_comp O.toMeasurableEquiv.measurableEmbedding h

set_option maxRecDepth 4096 in
private theorem pairedPlaneCoreAction_norm (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) :
    ‖coreToL2 (pairedPlaneCoreAction i t f)‖ = ‖coreToL2 f‖ := by
  calc
    _ = Real.sqrt (Complex.re (inner ℂ (coreToL2 (pairedPlaneCoreAction i t f))
        (coreToL2 (pairedPlaneCoreAction i t f)))) := norm_eq_sqrt_re_inner (𝕜 := ℂ) _
    _ = Real.sqrt (Complex.re (inner ℂ (coreToL2 f) (coreToL2 f))) :=
      congrArg (fun z : ℂ => Real.sqrt z.re) (pairedPlaneCoreAction_inner i t f f)
    _ = _ := (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).symm

set_option maxRecDepth 4096 in
/-- Extend the existing original plane action along the dense smooth-core embedding. -/
def pairedPlaneL2Action (i : SpaceIndex) (t : ℝ) : FullL2 2 ≃ₗᵢ[ℂ] FullL2 2 :=
  (pairedPlaneCoreAction i t).extendOfIsometry (coreToL2 (N := 2)) (coreToL2 (N := 2))
    coreToL2_dense coreToL2_dense (pairedPlaneCoreAction_norm i t)

set_option maxRecDepth 4096 in
theorem pairedPlaneL2Action_core (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) :
    pairedPlaneL2Action i t (coreToL2 f) = coreToL2 (pairedPlaneCoreAction i t f) :=
  (pairedPlaneCoreAction i t).extendOfIsometry_eq (coreToL2 (N := 2)) (coreToL2 (N := 2))
    coreToL2_dense coreToL2_dense (pairedPlaneCoreAction_norm i t) f

set_option maxRecDepth 4096 in
theorem pairedPlaneL2Action_symm_core (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) :
    (pairedPlaneL2Action i t).symm (coreToL2 f) = coreToL2 ((pairedPlaneCoreAction i t).symm f) :=
  (pairedPlaneCoreAction i t).extendOfIsometry_symm_eq (coreToL2 (N := 2)) (coreToL2 (N := 2))
    coreToL2_dense coreToL2_dense (pairedPlaneCoreAction_norm i t) f

#print axioms pairedPlaneCoreAction_inner
#print axioms pairedPlaneL2Action_core
#print axioms pairedPlaneL2Action_symm_core
end
end FCP.BFSSP3AuxHardyG18HBD20
