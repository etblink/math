import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQE0OriginalCoreEnergy
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68CCoreEnergyCompression

/-! Transfer the original invariant smooth-column Hardy bound through simultaneous graph approximation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD68D
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSCSQE0
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD35 FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD68C

private theorem regulated_bound_of_near {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (R : E → F) (hR : Continuous R) (C : ℝ) (x y : E)
    (near : ∀ δ : ℝ, 0 < δ → ∃ x' y' : E,
      dist x' x < δ ∧ dist y' y < δ ∧ ‖R x'‖ ^ 2 ≤ C * ‖y'‖ ^ 2) :
    ‖R x‖ ^ 2 ≤ C * ‖y‖ ^ 2 := by
  let S : Set (E × E) := {p | ‖R p.1‖ ^ 2 ≤ C * ‖p.2‖ ^ 2}
  have hclosed : IsClosed S :=
    isClosed_le ((hR.comp continuous_fst).norm.pow 2)
      (continuous_const.mul (continuous_snd.norm.pow 2))
  have hp : (x, y) ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    obtain ⟨x', y', hx, hy, h⟩ := near δ hδ
    refine ⟨(x', y'), h, ?_⟩
    rw [dist_comm, Prod.dist_eq, max_lt_iff]
    exact ⟨hx, hy⟩
  exact hclosed.closure_subset hp

attribute [local irreducible] pairedAlgebraData pairedGaugeData originalReciprocalFullL2CLM

/-- On the invariant core, the normalized energy equals the chosen original charge-output norm squared. -/
theorem pairedInvariantColumn_regulatedHardy {ε : ℝ} (hε : 0 < ε)
    (φ : SpinIndex → pairedGaugeData.invariantCore)
    (hc : PairedSmoothColumnIntertwines (fun b => (φ b).val)) (a : SpinIndex) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 (φ a).val)‖ ^ 2 ≤
      regulatedHardyConstant * ‖coreToL2 (pairedAlgebraData.charge a (φ a).val)‖ ^ 2 :=
  (originalBasisEnergy a (φ a)).symm ▸
    pairedSmoothColumn_regulatedHardy hε (fun b => (φ b).val) hc a

#print axioms pairedInvariantColumn_regulatedHardy

/-- Simultaneous approximation on the original invariant core suffices for the regulated graph bound. -/
theorem pairedRegulatedHardy_of_covariant_core_near {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) (x y : FullL2 2)
    (near : ∀ δ : ℝ, 0 < δ → ∃ φ : SpinIndex → pairedGaugeData.invariantCore,
      PairedSmoothColumnIntertwines (fun b => (φ b).val) ∧
      dist (coreToL2 (φ a).val) x < δ ∧
      dist (coreToL2 (pairedAlgebraData.charge a (φ a).val)) y < δ) :
    ‖originalReciprocalFullL2CLM hε x‖ ^ 2 ≤ regulatedHardyConstant * ‖y‖ ^ 2 := by
  apply regulated_bound_of_near _ (originalReciprocalFullL2CLM hε).continuous _ x y
  intro δ hδ
  obtain ⟨φ, hc, hx, hy⟩ := near δ hδ
  exact ⟨_, _, hx, hy, pairedInvariantColumn_regulatedHardy hε φ hc a⟩

#print axioms pairedRegulatedHardy_of_covariant_core_near
end
end FCP.BFSSP3AuxHardyG18HBD68D
