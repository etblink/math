import diagnostics.Fixed52ExchangeChunks.PhysicalMembership
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSLOC5OriginalHilbertWeakGraph
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSLOC6BOriginalHaarGraphTransfer
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSICDC0OriginalPhysicalCommonDomain

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52DomainAdapter
noncomputable section

open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData OAI.Laughlin.Rotation
open FCP.BFSSLOC5 FCP.BFSSLOC6A FCP.BFSSLOC6B FCP.BFSSICDB0 FCP.BFSSICDC0
open FCP.BFSSSU2PhysicalDomainD2B4 FCP.BFSSSU2PhysicalDomainD2B6
open FCP.BFSSSU2PhysicalDomainD2B7 FCP.BFSSSU2PhysicalDomainD2B9A
open FCP.BFSSSU2PhysicalDomainD2B9B FCP.BFSSSU2PhysicalDomainD2B10C
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSFixed52Independent FCP.BFSSFixed52PhysicalMembership

private def projectedCore (M : AlgebraData 2) (G : M.GaugeData)
    (f : SmoothCore 2) : G.invariantCore :=
  ⟨sourceHaarAverageCore M G f, sourceHaarAverageCore_mem_invariantCore M G f⟩

private theorem projectedCore_val (M : AlgebraData 2) (G : M.GaugeData)
    (f : SmoothCore 2) :
    (projectedCore M G f).val = sourceHaarAverageCore M G f := rfl

private theorem projectedCore_input (M : AlgebraData 2) (G : M.GaugeData)
    (f : SmoothCore 2) :
    sourceFullHaarAverageCLM M G (coreToL2 f) =
      coreToL2 (projectedCore M G f).val := by
  rw [projectedCore_val]
  exact sourceFullHaarAverageCLM_coreToL2_compat M G f

private theorem projectedCore_charge (M : AlgebraData 2) (G : M.GaugeData)
    (a : SpinIndex) (f : SmoothCore 2) :
    sourceFullHaarAverageCLM M G (coreToL2 (M.charge a f)) =
      coreToL2 (M.charge a (projectedCore M G f).val) := by
  rw [projectedCore_val]
  exact haar_individual_charge_commutes M G a f

/-- Project the ambient graph point. Only the input needs to be physical. -/
theorem ambient_graph_physical_input (M : AlgebraData 2) (G : M.GaugeData)
    (a : SpinIndex) (u v : FullL2 2) (hu : u ∈ G.physicalSpace)
    (hp : (u, v) ∈ closure (Set.range (fun f : SmoothCore 2 =>
      (coreToL2 f, coreToL2 (M.charge a f))))) :
    (u, sourceFullHaarAverageCLM M G v) ∈ originalIndividualClosedGraph M G a := by
  have h := source_projected_graph_mem M G a (sourceFullHaarAverageCLM M G)
    (projectedCore M G) (projectedCore_input M G) (projectedCore_charge M G a) u v hp
  rw [sourceFullHaarAverageCLM_fixed_physical M G u hu] at h
  exact h

theorem weak_pair_native_domain (a : SpinIndex)
    (u : pairedGaugeData.physicalSpace) (v : FullL2 2)
    (h : ∀ f : SmoothCore 2,
      inner ℂ (coreToL2 (pairedAlgebraData.charge a f)) (u : FullL2 2) =
        inner ℂ (coreToL2 f) v) :
    u ∈ (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).domain := by
  apply (paired_common_domain a u).mp
  refine ⟨sourceFullHaarAverageCLM pairedAlgebraData pairedGaugeData v, ?_⟩
  exact ambient_graph_physical_input pairedAlgebraData pairedGaugeData a
    (u : FullL2 2) v u.property
    (hilbert_pairing_mem_closed_graph pairedAlgebraData a (u : FullL2 2) v h)

attribute [local irreducible] pairedAlgebraData originalFixed52HilbertTrial normalizedFixed52HilbertTrial

def originalPhysicalTrial : pairedGaugeData.physicalSpace :=
  ⟨originalFixed52HilbertTrial, original_fixed52_physical⟩

def normalizedPhysicalTrial : pairedGaugeData.physicalSpace :=
  ⟨normalizedFixed52HilbertTrial, normalized_fixed52_physical⟩

theorem original_trial_native_domain_of_weak_pair (a : SpinIndex) (v : FullL2 2)
    (h : ∀ f : SmoothCore 2,
      inner ℂ (coreToL2 (pairedAlgebraData.charge a f)) originalFixed52HilbertTrial =
        inner ℂ (coreToL2 f) v) :
    originalPhysicalTrial ∈
      (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).domain :=
  weak_pair_native_domain a originalPhysicalTrial v h

theorem normalized_trial_native_domain_of_weak_pair (a : SpinIndex) (v : FullL2 2)
    (h : ∀ f : SmoothCore 2,
      inner ℂ (coreToL2 (pairedAlgebraData.charge a f)) normalizedFixed52HilbertTrial =
        inner ℂ (coreToL2 f) v) :
    normalizedPhysicalTrial ∈
      (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).domain :=
  weak_pair_native_domain a normalizedPhysicalTrial v h

#print axioms ambient_graph_physical_input
#print axioms weak_pair_native_domain
#print axioms original_trial_native_domain_of_weak_pair
#print axioms normalized_trial_native_domain_of_weak_pair

end
end FCP.BFSSFixed52DomainAdapter
