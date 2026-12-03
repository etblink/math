import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD53SecondChargeJointApproximation

/-! Check the common support bound and the literal input and output estimates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD53Independent
noncomputable section
open OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A FCP.BFSSP3AuxHardyG18HBD53

local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

set_option maxHeartbeats 600000 in
theorem original_paired_second_charge_joint_core_near (u : (H₀).domain)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η : SpinIndex → pairedGaugeData.invariantCore) (R : ℝ),
      (∀ (a : SpinIndex) (X : Boson 2), R < ‖X‖ → (η a).val X = 0) ∧
      (∀ a, dist (coreToL2 (η a).val)
        (Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2) < δ) ∧
      (∀ a b, dist (coreToL2 (pairedAlgebraData.charge b (η a).val))
        (originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a)) b) < δ) ∧
      (∀ a, dist (coreToL2 (pairedAlgebraData.charge a (η a).val)) (H₀ u : FullL2 2) < δ) := by
  obtain ⟨η, hnear⟩ := pairedSecondChargeJoint_core_near u hδ
  let supports : Set (Boson 2) := ⋃ a : SpinIndex, tsupport ((η a).val : Boson 2 → Fermion 2)
  have hc : IsCompact supports := isCompact_iUnion fun a => (η a).val.hasCompactSupport
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Boson 2)
  have hsupport (a : SpinIndex) (X : Boson 2) (hX : R < ‖X‖) : (η a).val X = 0 := by
    by_contra hne
    have hx : X ∈ tsupport ((η a).val : Boson 2 → Fermion 2) :=
      subset_tsupport ((η a).val : Boson 2 → Fermion 2) hne
    have hball := hR (show X ∈ supports from Set.mem_iUnion.mpr ⟨a, hx⟩)
    exact (not_le_of_gt hX) (by simpa only [Metric.mem_closedBall, dist_zero_right] using hball)
  have hbounds (a : SpinIndex) :
      dist (coreToL2 (η a).val) (Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2) < δ ∧
      dist (pairedAlgebraData.chargeVector (η a).val)
        (originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a))) < δ := by
    simpa only [Prod.dist_eq, max_lt_iff] using hnear a
  have hout (a b : SpinIndex) : dist (coreToL2 (pairedAlgebraData.charge b (η a).val))
      (originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a)) b) < δ := by
    change dist (pairedAlgebraData.chargeVector (η a).val b)
      (originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a)) b) < δ
    exact (dist_le_pi_dist (pairedAlgebraData.chargeVector (η a).val)
      (originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a))) b).trans_lt (hbounds a).2
  refine ⟨η, R, hsupport, fun a => (hbounds a).1, hout, fun a => ?_⟩
  simpa only [pairedSecondChargeJointInput_diagonal] using hout a a

#print axioms original_paired_second_charge_joint_core_near

end
end FCP.BFSSP3AuxHardyG18HBD53Independent
