import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD47SpinColumnHaarAverage
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD54CompactJointGraphAction

/-! Haar average the original charge graph before taking input or output coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD55
noncomputable section
open OAI.BFSSQuantum MeasureTheory
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AU
open FCP.BFSSP3AuxHardyG18HBD21
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34
open FCP.BFSSP3AuxHardyG18HBD47 FCP.BFSSP3AuxHardyG18HBD54
open scoped BigOperators Matrix.Norms.L2Operator

attribute [local instance] pairedRotationAmbient_topologicalGroup pairedCompactRotationGroup_compact

/-- Mix the outer columns by inverse spin after rotating each joint graph pair. -/
def pairedGraphColumnOrbit (p : SpinIndex → PairedGraphCarrier)
    (g : PairedRotationGroup) (a : SpinIndex) : PairedGraphCarrier :=
  ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g⁻¹ : PairedRotationGroup) b a) : ℂ) •
    pairedRotationGraphAction (g : RotationAmbient) (p b)

private theorem pairedGraphColumnOrbit_continuous (p : SpinIndex → PairedGraphCarrier)
    (a : SpinIndex) : Continuous (fun g : PairedRotationGroup => pairedGraphColumnOrbit p g a) := by
  have hs : Continuous pairedRotationSpinMatrix :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hspin : Continuous (fun g : PairedRotationGroup =>
    pairedRotationSpinMatrix (g : RotationAmbient)) := hs.comp continuous_subtype_val
  unfold pairedGraphColumnOrbit
  refine continuous_finsetSum Finset.univ fun b _ => ?_
  have hentry : Continuous (fun g : PairedRotationGroup =>
    pairedRotationSpinMatrix (g⁻¹ : PairedRotationGroup) b a) :=
    (continuous_apply a).comp ((continuous_apply b).comp (hspin.comp continuous_inv))
  have hpair : Continuous (fun g : PairedRotationGroup =>
    pairedRotationGraphAction (g : RotationAmbient) (p b)) :=
    (pairedRotationGraphAction_continuous (p b)).comp continuous_subtype_val
  exact (Complex.continuous_ofReal.comp hentry).smul hpair

theorem pairedGraphColumnOrbit_integrable (p : SpinIndex → PairedGraphCarrier) (a : SpinIndex) :
    Integrable (fun g => pairedGraphColumnOrbit p g a) pairedRotationHaar :=
  (pairedGraphColumnOrbit_continuous p a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The full pair contains both the averaged input and all averaged charge outputs. -/
def pairedGraphColumnAverage (p : SpinIndex → PairedGraphCarrier) (a : SpinIndex) :
    PairedGraphCarrier :=
  ∫ g, pairedGraphColumnOrbit p g a ∂pairedRotationHaar

theorem pairedGraphColumnAverage_fst (p : SpinIndex → PairedGraphCarrier) (a : SpinIndex) :
    (pairedGraphColumnAverage p a).1 = pairedSpinColumnAverage (fun b => (p b).1) a := by
  let fst := ContinuousLinearMap.fst ℂ (FullL2 2) (SpinIndex → FullL2 2)
  let orbit := fun g : PairedRotationGroup => pairedGraphColumnOrbit p g a
  change fst (∫ g, orbit g ∂pairedRotationHaar) = _
  rw [← fst.integral_comp_comm (pairedGraphColumnOrbit_integrable p a)]
  unfold pairedSpinColumnAverage
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  change fst (∑ b : SpinIndex,
    (↑(pairedRotationSpinMatrix (g⁻¹ : PairedRotationGroup) b a) : ℂ) •
      pairedRotationGraphAction (g : RotationAmbient) (p b)) =
    ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g⁻¹ : PairedRotationGroup) b a) : ℂ) •
      pairedRotationAction g (p b).1
  simp only [map_sum, map_smul]
  rfl

private theorem columnAverage_mem_closedSubmodule (S : Submodule ℂ PairedGraphCarrier)
    (hS : IsClosed (S : Set PairedGraphCarrier)) (p : SpinIndex → PairedGraphCarrier)
    (hp : ∀ (g : PairedRotationGroup) (b : SpinIndex),
      pairedRotationGraphAction (g : RotationAmbient) (p b) ∈ S) (a : SpinIndex) :
    pairedGraphColumnAverage p a ∈ S := by
  have hconvex : Convex ℝ (S : Set PairedGraphCarrier) := (S.restrictScalars ℝ).convex
  refine hconvex.integral_mem hS (Filter.Eventually.of_forall fun g => ?_)
    (pairedGraphColumnOrbit_integrable p a)
  unfold pairedGraphColumnOrbit
  exact S.sum_mem fun b _ => S.smul_mem _ (hp g b)

private theorem originalGraph_isClosed {N : ℕ} (M : AlgebraData N) (G : M.GaugeData) :
    IsClosed (originalMinimalClosedGraph M G : Set (FullL2 N × (SpinIndex → FullL2 N))) := by
  rw [originalMinimalClosedGraph_set_eq M G]
  exact isClosed_closure

set_option maxHeartbeats 600000 in
theorem pairedGraphColumnAverage_mem_physicalClosedGraph (p : SpinIndex → PairedGraphCarrier)
    (hp : ∀ b, p b ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData)
    (a : SpinIndex) :
    pairedGraphColumnAverage p a ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData :=
  columnAverage_mem_closedSubmodule (originalMinimalClosedGraph pairedAlgebraData pairedGaugeData)
    (originalGraph_isClosed pairedAlgebraData pairedGaugeData) p
    (fun g b => pairedRotationGraphAction_mem_physicalClosedGraph g (hp b)) a

#print axioms pairedGraphColumnOrbit_integrable
#print axioms pairedGraphColumnAverage_fst
#print axioms pairedGraphColumnAverage_mem_physicalClosedGraph
end
end FCP.BFSSP3AuxHardyG18HBD55
