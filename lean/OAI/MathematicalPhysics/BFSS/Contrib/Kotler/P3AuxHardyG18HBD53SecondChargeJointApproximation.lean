import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSRD1BOriginalIndividualHardy
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Simultaneous original invariant-core approximation of the second-charge inputs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD53
noncomputable section
open OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AP FCP.BFSSSU2PhysicalDomainL6H5E8AU
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSNAG0 FCP.BFSSNAG1 FCP.BFSSCSQF1 FCP.BFSSRD1A FCP.BFSSRD1B

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

/-- The actual second-charge input belongs to the common original charge domain. -/
def pairedSecondChargeJointInput (u : (H₀).domain) (a : SpinIndex) : (T₀).domain :=
  ⟨Q₀ a (pairedIndividualInput a (X₀ u)), by
    obtain ⟨w, hw, _⟩ := paired_charge_square_output a u
    rw [← paired_native_domain_eq a, ← hw]
    exact w.property⟩

/-- The diagonal of the joint output is the original Hamiltonian output. -/
theorem pairedSecondChargeJointInput_diagonal (u : (H₀).domain) (a : SpinIndex) :
    originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a)) a =
      (H₀ u : FullL2 2) := by
  obtain ⟨w, hw, hwH⟩ := paired_charge_square_output a u
  have hinput : pairedIndividualInput a (pairedSecondChargeJointInput u a) = w := by
    apply Subtype.ext
    change Q₀ a (pairedIndividualInput a (X₀ u)) = (w : P₀)
    exact hw.symm
  rw [paired_native_output, hinput, hwH]

private theorem choose_nearby_family {I F E : Type*} [PseudoMetricSpace E]
    (seed : F → E) (target : I → E)
    (hmem : ∀ a, target a ∈ closure (Set.range seed)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : I → F, ∀ a, dist (seed (η a)) (target a) < δ := by
  have hnear (a : I) : ∃ f : F, dist (seed f) (target a) < δ := by
    obtain ⟨f, hf⟩ := Metric.mem_closure_range_iff.mp (hmem a) δ hδ
    exact ⟨f, (dist_comm (seed f) (target a)).le.trans_lt hf⟩
  choose η hη using hnear
  exact ⟨η, hη⟩

private abbrev JointGraphPoint := FullL2 2 × (SpinIndex → FullL2 2)

set_option maxHeartbeats 600000 in
/-- One family of smooth invariant seeds approximates all the joint graph pairs. -/
theorem pairedSecondChargeJoint_core_near (u : (H₀).domain) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : SpinIndex → pairedGaugeData.invariantCore, ∀ a : SpinIndex,
      dist (coreToL2 (η a).val, pairedAlgebraData.chargeVector (η a).val)
        ((Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2),
          originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a))) < δ := by
  let seed (f : pairedGaugeData.invariantCore) : JointGraphPoint :=
    (coreToL2 f.val, pairedAlgebraData.chargeVector f.val)
  let target (a : SpinIndex) : JointGraphPoint :=
    ((Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2),
      originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a)))
  have hs : originalPhysicalCoreGraphSet pairedAlgebraData pairedGaugeData = Set.range seed := rfl
  have hgraph : (originalMinimalClosedGraph pairedAlgebraData pairedGaugeData : Set JointGraphPoint) =
      closure (Set.range seed) :=
    (originalMinimalClosedGraph_set_eq pairedAlgebraData pairedGaugeData).trans
      (congrArg (fun s : Set JointGraphPoint => closure s) hs)
  have htarget (a : SpinIndex) :
      target a ∈ (originalMinimalClosedGraph pairedAlgebraData pairedGaugeData : Set JointGraphPoint) :=
    source_column_point pairedAlgebraData pairedGaugeData (pairedSecondChargeJointInput u a)
  exact choose_nearby_family seed target (fun a => hgraph ▸ htarget a) hδ

#print axioms pairedSecondChargeJointInput_diagonal
#print axioms pairedSecondChargeJoint_core_near

end
end FCP.BFSSP3AuxHardyG18HBD53
