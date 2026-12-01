import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD11PairedSmoothCoreAction
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD23PairedOrbitalGaugeCommutation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD25PairedFermionFiberGaugeCommutation

/-! The original paired plane action preserves the gauge-invariant smooth core. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD26
noncomputable section
open MeasureTheory
open OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2 coreToL2_ae)
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD23 FCP.BFSSP3AuxHardyG18HBD25

set_option maxRecDepth 4096 in
private theorem invariantCore_of_pointwise {N : ℕ} {M : AlgebraData N}
    (G : M.GaugeData) (f : SmoothCore N)
    (hf : ∀ (g : GaugeGroup N) (X : Boson N), f (G.boson g X) = G.fermion g (f X)) :
    f ∈ G.invariantCore := by
  change coreToL2 f ∈ G.physicalSpace
  unfold AlgebraData.GaugeData.physicalSpace
  refine (Submodule.mem_iInf _).mpr fun g => ?_
  let v : FullL2 N := coreToL2 f
  change G.bosonPullback g v - G.fiberAction g v = 0
  apply sub_eq_zero.mpr
  apply Lp.ext_iff.mpr
  have hb := Lp.coeFn_compMeasurePreserving v (G.boson g).measurePreserving
  have hu := ContinuousLinearMap.coeFn_compLp
    (G.fermion g).toContinuousLinearEquiv.toContinuousLinearMap v
  have ha := (coreToL2_ae f).comp_tendsto
    (G.boson g).measurePreserving.quasiMeasurePreserving.tendsto_ae
  filter_upwards [hb, hu, ha, coreToL2_ae f] with X hXb hXu hXa hX
  calc
    G.bosonPullback g v X = v (G.boson g X) := hXb
    _ = f (G.boson g X) := hXa
    _ = G.fermion g (f X) := hf g X
    _ = G.fermion g (v X) := congrArg (G.fermion g) hX.symm
    _ = G.fiberAction g v X := hXu.symm

set_option maxRecDepth 4096 in
private theorem transport_invariantCore
    (T : SmoothCore 2 → SmoothCore 2) (R : Boson 2 → Boson 2) (U : Fermion 2 → Fermion 2)
    (hT : ∀ f X, T f X = U (f (R X)))
    (hR : ∀ (g : GaugeGroup 2) X, R (pairedGaugeData.boson g X) = pairedGaugeData.boson g (R X))
    (hU : ∀ (g : GaugeGroup 2) v, pairedGaugeData.fermion g (U v) = U (pairedGaugeData.fermion g v))
    {f : SmoothCore 2} (hf : f ∈ pairedGaugeData.invariantCore) :
    T f ∈ pairedGaugeData.invariantCore := by
  apply invariantCore_of_pointwise pairedGaugeData (T f)
  intro g X
  calc
    T f (pairedGaugeData.boson g X) = U (f (R (pairedGaugeData.boson g X))) := hT f _
    _ = U (f (pairedGaugeData.boson g (R X))) := by rw [hR g X]
    _ = U (pairedGaugeData.fermion g (f (R X))) :=
      congrArg U (pairedGaugeData.invariantCore_equivariant ⟨f, hf⟩ g (R X))
    _ = pairedGaugeData.fermion g (U (f (R X))) := (hU g (f (R X))).symm
    _ = pairedGaugeData.fermion g (T f X) := congrArg (pairedGaugeData.fermion g) (hT f X).symm

set_option maxRecDepth 4096 in
theorem pairedPlaneCoreAction_mem_invariantCore (i : SpaceIndex) (t : ℝ)
    {f : SmoothCore 2} (hf : f ∈ pairedGaugeData.invariantCore) :
    pairedPlaneCoreAction i t f ∈ pairedGaugeData.invariantCore :=
  transport_invariantCore (pairedPlaneCoreAction i t) (orbitalPlaneIsometry i t)
    (planeFiber pairedAlgebraData i t) (pairedPlaneCoreAction_apply i t)
    (pairedOrbitalGauge_commutes i t) (pairedPlaneFiber_gauge_commutes i t) hf

set_option maxRecDepth 4096 in
theorem pairedPlaneCoreAction_symm_mem_invariantCore (i : SpaceIndex) (t : ℝ)
    {f : SmoothCore 2} (hf : f ∈ pairedGaugeData.invariantCore) :
    (pairedPlaneCoreAction i t).symm f ∈ pairedGaugeData.invariantCore :=
  transport_invariantCore (pairedPlaneCoreAction i t).symm (orbitalPlaneIsometry i t).symm
    (planeFiber pairedAlgebraData i t).symm (pairedPlaneCoreAction_symm_apply i t)
    (pairedOrbitalGauge_symm_commutes i t) (pairedPlaneFiber_symm_gauge_commutes i t) hf

#print axioms pairedPlaneCoreAction_mem_invariantCore
#print axioms pairedPlaneCoreAction_symm_mem_invariantCore
end
end FCP.BFSSP3AuxHardyG18HBD26
