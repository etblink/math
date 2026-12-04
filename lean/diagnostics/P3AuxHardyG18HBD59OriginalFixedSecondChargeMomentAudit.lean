import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD59SmoothColumnRegulatedMoments
import diagnostics.P3AuxHardyG18HBD58OriginalFixedSecondChargeSmoothColumnsAudit

/-! Add the literal regulated moment to the actual second-charge approximation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD59Independent
noncomputable section
open OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD46
open FCP.BFSSP3AuxHardyG18HBD53 FCP.BFSSP3AuxHardyG18HBD58Independent FCP.BFSSP3AuxHardyG18HBD59
open scoped BigOperators

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

set_option maxHeartbeats 800000 in
theorem original_fixed_second_charge_smooth_graph_near_with_moments (u : (H₀).domain)
    (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (φ : SpinIndex → pairedGaugeData.invariantCore) (R : ℝ),
      (∀ a, tsupport ((φ a).val : Boson 2 → Fermion 2) ⊆ Metric.closedBall 0 R) ∧
      PairedSmoothColumnIntertwines (fun a => (φ a).val) ∧
      (∀ a, OriginalRegulatedNinthAxisMoment ε (φ a).val) ∧
      (∀ v : SpinIndex → ℂ,
        OriginalRegulatedNinthAxisMoment ε (∑ a : SpinIndex, v a • φ a).val) ∧
      (∀ a, dist (coreToL2 (φ a).val) (Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2) < δ) ∧
      (∀ a b, dist (coreToL2 (pairedAlgebraData.charge b (φ a).val))
        (originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a)) b) < δ) ∧
      (∀ a, dist (coreToL2 (pairedAlgebraData.charge a (φ a).val)) (H₀ u : FullL2 2) < δ) := by
  obtain ⟨φ, R, hs, hc, hin, hout, hdiag⟩ :=
    original_fixed_second_charge_smooth_covariant_graph_near u hu hδ
  refine ⟨φ, R, hs, hc, originalRegulatedNinthAxisMoment_smoothColumn hε _ hc, ?_, hin, hout, hdiag⟩
  intro v
  have hsum : (∑ a : SpinIndex, v a • φ a).val = ∑ a : SpinIndex, v a • (φ a).val := by
    change pairedGaugeData.invariantCore.subtype (∑ a : SpinIndex, v a • φ a) = _
    simp only [map_sum, map_smul, Submodule.subtype_apply]
  rw [hsum]
  exact originalRegulatedNinthAxisMoment_smoothColumn_sum hε _ hc v

#print axioms original_fixed_second_charge_smooth_graph_near_with_moments
end
end FCP.BFSSP3AuxHardyG18HBD59Independent
