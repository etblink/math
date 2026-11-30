import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD19PairedChargeCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD20PairedPlaneL2Action

/-! Pull back the original joint charge graph along the original plane action. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD21
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7
open FCP.BFSSP3AuxHardyG18HBD20
open scoped BigOperators
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD19

abbrev PairedGraphCarrier := FullL2 2 × (SpinIndex → FullL2 2)

set_option maxRecDepth 4096 in
/-- The inverse orbital and fiber action with the transpose spin coefficients on charge outputs. -/
def pairedPlaneGraphPullback (i : SpaceIndex) (t : ℝ) (p : PairedGraphCarrier) :
    PairedGraphCarrier :=
  ((pairedPlaneL2Action i t).symm p.1,
    fun α => ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
      (pairedPlaneL2Action i t).symm (p.2 ν))

set_option maxRecDepth 4096 in
theorem pairedPlaneGraphPullback_continuous (i : SpaceIndex) (t : ℝ) :
    Continuous (pairedPlaneGraphPullback i t) := by
  have hU : Continuous ((pairedPlaneL2Action i t).symm : FullL2 2 → FullL2 2) :=
    (pairedPlaneL2Action i t).symm.continuous
  unfold pairedPlaneGraphPullback
  refine (hU.comp continuous_fst).prodMk (continuous_pi fun α => ?_)
  refine continuous_finsetSum Finset.univ fun ν _ => ?_
  have hsnd : Continuous (fun p : PairedGraphCarrier => p.2) := continuous_snd
  have heval : Continuous (fun y : SpinIndex → FullL2 2 => y ν) := continuous_apply ν
  have hcoord : Continuous (fun p : PairedGraphCarrier => p.2 ν) := heval.comp hsnd
  have hinv : Continuous (fun p : PairedGraphCarrier =>
      (pairedPlaneL2Action i t).symm (p.2 ν)) := hU.comp hcoord
  have hcoef : Continuous (fun _ : PairedGraphCarrier =>
      (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ)) := continuous_const
  exact hcoef.smul hinv

set_option maxRecDepth 4096 in
theorem pairedPlaneGraphPullback_core (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) :
    Set.MapsTo (pairedPlaneGraphPullback i t)
      (pairedAlgebraData.fullCoreGraph : Set PairedGraphCarrier)
      (pairedAlgebraData.fullCoreGraph : Set PairedGraphCarrier) := by
  rintro _ ⟨f, rfl⟩
  refine ⟨(pairedPlaneCoreAction i t).symm f, ?_⟩
  apply Prod.ext
  · exact (pairedPlaneL2Action_symm_core i t f).symm
  · funext α
    change coreToL2 (pairedAlgebraData.charge α ((pairedPlaneCoreAction i t).symm f)) =
      ∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) •
        (pairedPlaneL2Action i t).symm (coreToL2 (pairedAlgebraData.charge ν f))
    have h := congrArg (fun g : SmoothCore 2 => (pairedPlaneCoreAction i t).symm g)
      (pairedCharge_covariance i hi t α ((pairedPlaneCoreAction i t).symm f))
    have hL2 := congrArg (fun g : SmoothCore 2 => coreToL2 g) h
    simpa only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, map_sum, map_smul,
      ← pairedPlaneL2Action_symm_core i t] using hL2

set_option maxRecDepth 4096 in
/-- Continuity carries the original core-graph covariance to the original closed joint graph. -/
theorem pairedPlaneGraphPullback_closed (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    {p : PairedGraphCarrier} (hp : p ∈ pairedAlgebraData.fullClosedGraph) :
    pairedPlaneGraphPullback i t p ∈ pairedAlgebraData.fullClosedGraph := by
  let C : Set PairedGraphCarrier := pairedAlgebraData.fullCoreGraph
  let S : Set PairedGraphCarrier := pairedPlaneGraphPullback i t ⁻¹' closure C
  have hclosed : IsClosed S :=
    (isClosed_closure (s := C)).preimage (pairedPlaneGraphPullback_continuous i t)
  have hcore : C ⊆ S := by
    intro q hq
    exact subset_closure (pairedPlaneGraphPullback_core i hi t hq)
  exact closure_minimal hcore hclosed hp

#print axioms pairedPlaneGraphPullback_continuous
#print axioms pairedPlaneGraphPullback_core
#print axioms pairedPlaneGraphPullback_closed
end
end FCP.BFSSP3AuxHardyG18HBD21
