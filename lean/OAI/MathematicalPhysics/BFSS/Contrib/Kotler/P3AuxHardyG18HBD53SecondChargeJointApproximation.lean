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

set_option maxHeartbeats 600000 in
private theorem source_joint_core_near {N : ℕ} {I : Type*} (M : AlgebraData N) (G : M.GaugeData)
    (v : I → (originalMinimalPhysicalHilbertChargeColumn M G).domain) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : I → G.invariantCore, ∀ a,
      dist (coreToL2 (η a).val, M.chargeVector (η a).val)
        (((v a : G.physicalSpace) : FullL2 N),
          originalMinimalHilbertOutputEquiv (originalMinimalPhysicalHilbertChargeColumn M G (v a))) < δ := by
  let target (a : I) : FullL2 N × (SpinIndex → FullL2 N) :=
    (((v a : G.physicalSpace) : FullL2 N),
      originalMinimalHilbertOutputEquiv (originalMinimalPhysicalHilbertChargeColumn M G (v a)))
  have hnear (a : I) : ∃ f : G.invariantCore,
      dist (coreToL2 f.val, M.chargeVector f.val) (target a) < δ := by
    have hc : target a ∈ (originalMinimalClosedGraph M G : Set (FullL2 N × (SpinIndex → FullL2 N))) :=
      source_column_point M G (v a)
    have hp : target a ∈ closure (originalPhysicalCoreGraphSet M G) :=
      (originalMinimalClosedGraph_set_eq M G) ▸ hc
    obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.mp hp δ hδ
    have hseed : q ∈ Set.range (fun f : G.invariantCore =>
        (coreToL2 f.val, M.chargeVector f.val)) := hq
    obtain ⟨f, hf⟩ := hseed
    have heq : (coreToL2 f.val, M.chargeVector f.val) = q := hf
    refine ⟨f, ?_⟩
    rw [heq, dist_comm]
    exact hdist
  choose η hη using hnear
  exact ⟨η, hη⟩

set_option maxHeartbeats 600000 in
/-- One family of smooth invariant seeds approximates all the joint graph pairs. -/
theorem pairedSecondChargeJoint_core_near (u : (H₀).domain) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : SpinIndex → pairedGaugeData.invariantCore, ∀ a : SpinIndex,
      dist (coreToL2 (η a).val, pairedAlgebraData.chargeVector (η a).val)
        ((Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2),
          originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a))) < δ := by
  exact source_joint_core_near pairedAlgebraData pairedGaugeData
    (pairedSecondChargeJointInput u) hδ

#print axioms pairedSecondChargeJointInput_diagonal
#print axioms pairedSecondChargeJoint_core_near

end
end FCP.BFSSP3AuxHardyG18HBD53
