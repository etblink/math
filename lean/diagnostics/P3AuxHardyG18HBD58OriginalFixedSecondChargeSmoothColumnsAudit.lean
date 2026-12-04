import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD46SmoothColumnTurns
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD58FixedSecondChargeGraphColumns
import diagnostics.P3AuxHardyG18HBD53OriginalSecondChargeJointApproximationAudit
import diagnostics.P3AuxHardyG18HBD57OriginalJointGraphHaarRepresentativesAudit

/-! Recover covariant original invariant-core approximants of the actual second-charge columns. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD58Independent
noncomputable section
open OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A
open FCP.BFSSP3AuxHardyG18HBD21 FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD46
open FCP.BFSSP3AuxHardyG18HBD53 FCP.BFSSP3AuxHardyG18HBD53Independent
open FCP.BFSSP3AuxHardyG18HBD57Independent FCP.BFSSP3AuxHardyG18HBD58

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

private theorem column_dist_lt {E : Type*} [PseudoMetricSpace E]
    (p q : SpinIndex → E × (SpinIndex → E)) {r : ℝ} (hr : 0 < r)
    (hin : ∀ a, dist (p a).1 (q a).1 < r)
    (hout : ∀ a b, dist ((p a).2 b) ((q a).2 b) < r) : dist p q < r := by
  refine (dist_pi_lt_iff hr).mpr fun a => ?_
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hin a, (dist_pi_lt_iff hr).mpr (hout a)⟩

set_option maxHeartbeats 1000000 in
theorem original_fixed_second_charge_smooth_covariant_graph_near (u : (H₀).domain)
    (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : SpinIndex → pairedGaugeData.invariantCore) (R : ℝ),
      (∀ a, tsupport ((φ a).val : Boson 2 → Fermion 2) ⊆ Metric.closedBall 0 R) ∧
      PairedSmoothColumnIntertwines (fun a => (φ a).val) ∧
      (∀ a, dist (coreToL2 (φ a).val) (Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2) < δ) ∧
      (∀ a b, dist (coreToL2 (pairedAlgebraData.charge b (φ a).val))
        (originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a)) b) < δ) ∧
      (∀ a, dist (coreToL2 (pairedAlgebraData.charge a (φ a).val)) (H₀ u : FullL2 2) < δ) := by
  have hsmall : 0 < δ / 256 := div_pos hδ (by norm_num)
  obtain ⟨η, R, hsupport, hin, hout, _⟩ := original_paired_second_charge_joint_core_near u hsmall
  let seed : SpinIndex → PairedGraphCarrier := fun b =>
    (coreToL2 (η b).val, pairedAlgebraData.chargeVector (η b).val)
  let target := pairedSecondChargeGraphColumn u
  have hnear : dist seed target < δ / 256 :=
    column_dist_lt seed target hsmall hin hout
  obtain ⟨φ, _, hφSupport, hφIntertwines, hφNear⟩ :=
    original_smooth_haar_columns_near_intertwining_graph η R hsupport target
      (pairedSecondChargeGraphColumn_mem u)
      (pairedSecondChargeGraphColumn_input_intertwines u hu) hnear
  have hcoords (a : SpinIndex) :
      dist (coreToL2 (φ a).val) (target a).1 < δ ∧
      dist (pairedAlgebraData.chargeVector (φ a).val) (target a).2 < δ := by
    simpa only [Prod.dist_eq, max_lt_iff] using hφNear a
  have houtput (a b : SpinIndex) : dist (coreToL2 (pairedAlgebraData.charge b (φ a).val))
      (originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a)) b) < δ :=
    (dist_le_pi_dist (pairedAlgebraData.chargeVector (φ a).val) (target a).2 b).trans_lt (hcoords a).2
  refine ⟨φ, R, hφSupport, hφIntertwines, fun a => (hcoords a).1, houtput, fun a => ?_⟩
  simpa only [pairedSecondChargeJointInput_diagonal] using houtput a a

#print axioms original_fixed_second_charge_smooth_covariant_graph_near
end
end FCP.BFSSP3AuxHardyG18HBD58Independent
