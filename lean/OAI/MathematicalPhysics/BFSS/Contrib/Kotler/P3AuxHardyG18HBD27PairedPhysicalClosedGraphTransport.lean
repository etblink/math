import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD22PairedClosedGraphPushforward
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD26PairedInvariantCoreTransport
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6H5E8AUOriginalMinimalClosedChargeLinearPMapProbe

/-! Transport of the original minimal physical closed joint charge graph. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD27
noncomputable section
open OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AP FCP.BFSSSU2PhysicalDomainL6H5E8AU
open FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD20
open FCP.BFSSP3AuxHardyG18HBD21 FCP.BFSSP3AuxHardyG18HBD22 FCP.BFSSP3AuxHardyG18HBD26

set_option maxRecDepth 4096 in
private theorem transport_core_pair
    (F : PairedGraphCarrier → PairedGraphCarrier) (T : SmoothCore 2 → SmoothCore 2)
    (hgraph : ∀ {p : PairedGraphCarrier},
      p ∈ pairedAlgebraData.fullClosedGraph → F p ∈ pairedAlgebraData.fullClosedGraph)
    (hinput : ∀ f : SmoothCore 2,
      (F (coreToL2 f, pairedAlgebraData.chargeVector f)).1 = coreToL2 (T f))
    (f : SmoothCore 2) :
    F (coreToL2 f, pairedAlgebraData.chargeVector f) =
      (coreToL2 (T f), pairedAlgebraData.chargeVector (T f)) := by
  let q : PairedGraphCarrier := (coreToL2 f, pairedAlgebraData.chargeVector f)
  let q' : PairedGraphCarrier := (coreToL2 (T f), pairedAlgebraData.chargeVector (T f))
  change F q = q'
  have hq : q ∈ pairedAlgebraData.fullCoreGraph := ⟨f, rfl⟩
  have hq' : q' ∈ pairedAlgebraData.fullCoreGraph := ⟨T f, rfl⟩
  have hFq : F q ∈ pairedAlgebraData.fullClosedGraph := hgraph (subset_closure hq)
  have hfst : (F q).1 = q'.1 := hinput f
  have hy : (q'.1, (F q).2) ∈ pairedAlgebraData.fullClosedGraph := by
    rw [← hfst]
    exact hFq
  have hz : (q'.1, q'.2) ∈ pairedAlgebraData.fullClosedGraph := subset_closure hq'
  exact Prod.ext hfst (pairedAlgebraData.fullClosedGraph_unique hy hz)

private theorem mapsTo_invariant_range {X Y : Type*}
    (S : Set X) (gen : X → Y) (T : X → X) (F : Y → Y)
    (hT : Set.MapsTo T S S) (hpair : ∀ x : X, F (gen x) = gen (T x)) :
    Set.MapsTo F (Set.range (fun x : S => gen x.val))
      (Set.range (fun x : S => gen x.val)) := by
  apply Set.mapsTo_range_iff.mpr
  intro x
  exact ⟨⟨T x.val, hT x.prop⟩, (hpair x.val).symm⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem transport_physicalClosedGraph
    (F : PairedGraphCarrier → PairedGraphCarrier) (T : SmoothCore 2 → SmoothCore 2)
    (hcontinuous : Continuous F)
    (hgraph : ∀ {p : PairedGraphCarrier},
      p ∈ pairedAlgebraData.fullClosedGraph → F p ∈ pairedAlgebraData.fullClosedGraph)
    (hcore : ∀ {f : SmoothCore 2},
      f ∈ pairedGaugeData.invariantCore → T f ∈ pairedGaugeData.invariantCore)
    (hinput : ∀ f : SmoothCore 2,
      (F (coreToL2 f, pairedAlgebraData.chargeVector f)).1 = coreToL2 (T f))
    {p : PairedGraphCarrier}
    (hp : p ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData) :
    F p ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData := by
  let S : Set (SmoothCore 2) := pairedGaugeData.invariantCore
  let gen (f : SmoothCore 2) : PairedGraphCarrier :=
    (coreToL2 f, pairedAlgebraData.chargeVector f)
  have hT : Set.MapsTo T S S := fun _ hf => hcore hf
  have hpair : ∀ f : SmoothCore 2, F (gen f) = gen (T f) :=
    fun f => transport_core_pair F T hgraph hinput f
  have hmap := mapsTo_invariant_range S gen T F hT hpair
  have hrange : Set.range (fun f : S => gen f.val) =
      originalPhysicalCoreGraphSet pairedAlgebraData pairedGaugeData := rfl
  rw [hrange] at hmap
  have hclosed := originalMinimalClosedGraph_set_eq pairedAlgebraData pairedGaugeData
  change p ∈ (originalMinimalClosedGraph pairedAlgebraData pairedGaugeData : Set PairedGraphCarrier) at hp
  change F p ∈ (originalMinimalClosedGraph pairedAlgebraData pairedGaugeData : Set PairedGraphCarrier)
  rw [hclosed] at hp ⊢
  exact (hmap.closure hcontinuous) hp

set_option maxRecDepth 4096 in
theorem pairedPlaneGraphPushforward_mem_physicalClosedGraph (i : SpaceIndex)
    (hi : i ≠ 8) (t : ℝ) {p : PairedGraphCarrier}
    (hp : p ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData) :
    pairedPlaneGraphPushforward i t p ∈
      originalMinimalClosedGraph pairedAlgebraData pairedGaugeData :=
  transport_physicalClosedGraph (pairedPlaneGraphPushforward i t) (pairedPlaneCoreAction i t)
    (pairedPlaneGraphPushforward_continuous i t) (pairedPlaneGraphPushforward_closed i hi t)
    (pairedPlaneCoreAction_mem_invariantCore i t) (pairedPlaneL2Action_core i t) hp

set_option maxRecDepth 4096 in
theorem pairedPlaneGraphPullback_mem_physicalClosedGraph (i : SpaceIndex)
    (hi : i ≠ 8) (t : ℝ) {p : PairedGraphCarrier}
    (hp : p ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData) :
    pairedPlaneGraphPullback i t p ∈
      originalMinimalClosedGraph pairedAlgebraData pairedGaugeData :=
  transport_physicalClosedGraph (pairedPlaneGraphPullback i t) (pairedPlaneCoreAction i t).symm
    (pairedPlaneGraphPullback_continuous i t) (pairedPlaneGraphPullback_closed i hi t)
    (pairedPlaneCoreAction_symm_mem_invariantCore i t) (pairedPlaneL2Action_symm_core i t) hp

#print axioms pairedPlaneGraphPushforward_mem_physicalClosedGraph
#print axioms pairedPlaneGraphPullback_mem_physicalClosedGraph
end
end FCP.BFSSP3AuxHardyG18HBD27
