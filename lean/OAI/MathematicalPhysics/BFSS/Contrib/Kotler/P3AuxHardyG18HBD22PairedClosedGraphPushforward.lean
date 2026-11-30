import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD21PairedClosedGraphPullback

/-! Push forward the original joint charge graph along the original plane action. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD22
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7
open FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD21
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD15 FCP.BFSSP3AuxHardyG18HBD19
open scoped BigOperators Matrix.Norms.Operator

set_option maxRecDepth 4096 in
/-- Apply the forward Hilbert action to the state and mix the charge outputs by the spin matrix. -/
def pairedPlaneGraphPushforward (i : SpaceIndex) (t : ℝ) (p : PairedGraphCarrier) :
    PairedGraphCarrier :=
  (pairedPlaneL2Action i t p.1,
    fun β => ∑ α : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t β α) : ℂ) •
      pairedPlaneL2Action i t (p.2 α))

set_option maxRecDepth 4096 in
theorem pairedPlaneGraphPushforward_continuous (i : SpaceIndex) (t : ℝ) :
    Continuous (pairedPlaneGraphPushforward i t) := by
  have hU : Continuous (pairedPlaneL2Action i t : FullL2 2 → FullL2 2) :=
    (pairedPlaneL2Action i t).continuous
  unfold pairedPlaneGraphPushforward
  refine (hU.comp continuous_fst).prodMk (continuous_pi fun β => ?_)
  refine continuous_finsetSum Finset.univ fun α _ => ?_
  have hsnd : Continuous (fun p : PairedGraphCarrier => p.2) := continuous_snd
  have heval : Continuous (fun y : SpinIndex → FullL2 2 => y α) := continuous_apply α
  have hcoord : Continuous (fun p : PairedGraphCarrier => p.2 α) := heval.comp hsnd
  have hfwd : Continuous (fun p : PairedGraphCarrier =>
      pairedPlaneL2Action i t (p.2 α)) := hU.comp hcoord
  have hcoef : Continuous (fun _ : PairedGraphCarrier =>
      (↑(realSpinPlaneRotation pairedAlgebraData i t β α) : ℂ)) := continuous_const
  exact hcoef.smul hfwd

set_option maxRecDepth 4096 in
private theorem spin_rows_contract (i : SpaceIndex) (t : ℝ) (β ν : SpinIndex) :
    (∑ α : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t β α) : ℂ) *
      (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ)) =
      if β = ν then (1 : ℂ) else 0 := by
  let S : GammaMatrix := realSpinPlaneRotation pairedAlgebraData i t
  have h : (∑ α : SpinIndex, S β α * S ν α) = (if β = ν then (1 : ℝ) else 0) := by
    have hentry := congrArg (fun T : GammaMatrix => T β ν)
      (realSpinPlaneRotation_orthogonal pairedAlgebraData i t).2
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hentry
  calc
    _ = ∑ α : SpinIndex, (↑(S β α * S ν α) : ℂ) := by
      apply Finset.sum_congr rfl
      intro α _
      exact (Complex.ofReal_mul (S β α) (S ν α)).symm
    _ = (↑(∑ α : SpinIndex, S β α * S ν α) : ℂ) :=
      (RCLike.ofReal_sum (K := ℂ) Finset.univ (fun α : SpinIndex => S β α * S ν α)).symm
    _ = (↑(if β = ν then (1 : ℝ) else 0) : ℂ) :=
      congrArg (fun z : ℝ => (z : ℂ)) h
    _ = _ := by
      by_cases hEq : β = ν <;> simp [hEq]

set_option maxRecDepth 4096 in
private theorem pairedCharge_pushforward (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (β : SpinIndex) (f : SmoothCore 2) :
    (∑ α : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t β α) : ℂ) •
      pairedPlaneCoreAction i t (pairedAlgebraData.charge α f)) =
      pairedAlgebraData.charge β (pairedPlaneCoreAction i t f) := by
  let S (a b : SpinIndex) : ℂ := realSpinPlaneRotation pairedAlgebraData i t a b
  let y (ν : SpinIndex) : SmoothCore 2 :=
    pairedAlgebraData.charge ν (pairedPlaneCoreAction i t f)
  calc
    _ = ∑ α : SpinIndex, S β α • (∑ ν : SpinIndex, S ν α • y ν) := by
      apply Finset.sum_congr rfl
      intro α _
      exact congrArg (fun g : SmoothCore 2 => S β α • g) (pairedCharge_covariance i hi t α f)
    _ = ∑ ν : SpinIndex, (∑ α : SpinIndex, S β α * S ν α) • y ν :=
      refold_weighted_sum (fun α : SpinIndex => S β α)
        (fun α ν : SpinIndex => S ν α) y
    _ = ∑ ν : SpinIndex, (if β = ν then (1 : ℂ) else 0) • y ν := by
      apply Finset.sum_congr rfl
      intro ν _
      exact congrArg (fun z : ℂ => z • y ν) (spin_rows_contract i t β ν)
    _ = ∑ ν : SpinIndex, if β = ν then y ν else 0 := by
      apply Finset.sum_congr rfl
      intro ν _
      by_cases hEq : β = ν <;> simp [hEq]
    _ = y β := by simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := rfl

set_option maxRecDepth 4096 in
theorem pairedPlaneGraphPushforward_core (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) :
    Set.MapsTo (pairedPlaneGraphPushforward i t)
      (pairedAlgebraData.fullCoreGraph : Set PairedGraphCarrier)
      (pairedAlgebraData.fullCoreGraph : Set PairedGraphCarrier) := by
  rintro _ ⟨f, rfl⟩
  refine ⟨pairedPlaneCoreAction i t f, ?_⟩
  apply Prod.ext
  · exact (pairedPlaneL2Action_core i t f).symm
  · funext β
    change coreToL2 (pairedAlgebraData.charge β (pairedPlaneCoreAction i t f)) =
      ∑ α : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t β α) : ℂ) •
        pairedPlaneL2Action i t (coreToL2 (pairedAlgebraData.charge α f))
    have h := congrArg (fun g : SmoothCore 2 => coreToL2 g) (pairedCharge_pushforward i hi t β f).symm
    simpa only [map_sum, map_smul, ← pairedPlaneL2Action_core i t] using h

set_option maxRecDepth 4096 in
/-- Transfer the forward covariance to the closure of the original joint core graph. -/
theorem pairedPlaneGraphPushforward_closed (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    {p : PairedGraphCarrier} (hp : p ∈ pairedAlgebraData.fullClosedGraph) :
    pairedPlaneGraphPushforward i t p ∈ pairedAlgebraData.fullClosedGraph := by
  let C : Set PairedGraphCarrier := pairedAlgebraData.fullCoreGraph
  let S : Set PairedGraphCarrier := pairedPlaneGraphPushforward i t ⁻¹' closure C
  have hclosed : IsClosed S :=
    (isClosed_closure (s := C)).preimage (pairedPlaneGraphPushforward_continuous i t)
  have hcore : C ⊆ S := by
    intro q hq
    exact subset_closure (pairedPlaneGraphPushforward_core i hi t hq)
  exact closure_minimal hcore hclosed hp

#print axioms pairedPlaneGraphPushforward_continuous
#print axioms pairedPlaneGraphPushforward_core
#print axioms pairedPlaneGraphPushforward_closed
end
end FCP.BFSSP3AuxHardyG18HBD22
