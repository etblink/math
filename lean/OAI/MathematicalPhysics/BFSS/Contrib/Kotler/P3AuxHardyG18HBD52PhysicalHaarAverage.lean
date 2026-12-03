import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD50PointwiseHaarL2
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD26PairedInvariantCoreTransport

/-! Physicality of the original spin-column Haar average of invariant-core columns. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD52
noncomputable section
open OAI.BFSSQuantum MeasureTheory
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD26
open FCP.BFSSP3AuxHardyG18HBD30 FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34 FCP.BFSSP3AuxHardyG18HBD47
open FCP.BFSSP3AuxHardyG18HBD48 FCP.BFSSP3AuxHardyG18HBD50
open scoped BigOperators Matrix.Norms.L2Operator

local notation "P₀" => pairedGaugeData.physicalSpace

private theorem pairedPlaneWord_invariantCore (w : List PairedPlaneStep)
    {f : SmoothCore 2} (hf : f ∈ pairedGaugeData.invariantCore) :
    ∃ k : SmoothCore 2, k ∈ pairedGaugeData.invariantCore ∧
      coreToL2 k = pairedPlaneWordAction w (coreToL2 f) := by
  induction w with
  | nil => exact ⟨f, hf, rfl⟩
  | cons s w ih =>
    obtain ⟨k, hk, heq⟩ := ih
    rcases s with ⟨i, t, inverse⟩
    cases inverse
    · refine ⟨pairedPlaneCoreAction i.val t k,
        pairedPlaneCoreAction_mem_invariantCore i.val t hk, ?_⟩
      change coreToL2 (pairedPlaneCoreAction i.val t k) =
        pairedPlaneL2Action i.val t (pairedPlaneWordAction w (coreToL2 f))
      rw [← heq, pairedPlaneL2Action_core]
    · refine ⟨(pairedPlaneCoreAction i.val t).symm k,
        pairedPlaneCoreAction_symm_mem_invariantCore i.val t hk, ?_⟩
      change coreToL2 ((pairedPlaneCoreAction i.val t).symm k) =
        (pairedPlaneL2Action i.val t).symm (pairedPlaneWordAction w (coreToL2 f))
      rw [← heq, pairedPlaneL2Action_symm_core]

private theorem pairedRotationL2_core_mem_physical (g : PairedRotationGroup)
    {f : SmoothCore 2} (hf : f ∈ pairedGaugeData.invariantCore) :
    pairedRotationL2 (g : RotationAmbient) (coreToL2 f) ∈ P₀ := by
  have hlimit : pairedRotationL2 (g : RotationAmbient) (coreToL2 f) ∈
      closure (Set.range fun w : List PairedPlaneStep => pairedPlaneWordAction w (coreToL2 f)) := by
    simpa only [pairedRotationL2_word] using
      pairedCompactRotation_eval_mem_wordClosure
        (fun h : RotationAmbient => pairedRotationL2 h (coreToL2 f))
        (pairedRotationL2_strongContinuous (coreToL2 f)) g
  have hwords : Set.range (fun w : List PairedPlaneStep =>
      pairedPlaneWordAction w (coreToL2 f)) ⊆ (P₀ : Set (FullL2 2)) := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨k, hk, heq⟩ := pairedPlaneWord_invariantCore w hf
    change pairedPlaneWordAction w (coreToL2 f) ∈ P₀
    rw [← heq]
    change coreToL2 k ∈ P₀ at hk
    exact hk
  exact closure_minimal hwords pairedGaugeData.physicalSpace_closed hlimit

set_option maxHeartbeats 600000 in
/-- Spin-column averaging preserves the original physical space for invariant-core seeds. -/
theorem pairedSpinColumnAverage_mem_physical (η : SpinIndex → SmoothCore 2)
    (hη : ∀ b, η b ∈ pairedGaugeData.invariantCore) (a : SpinIndex) :
    pairedSpinColumnAverage (fun b => coreToL2 (η b)) a ∈ P₀ := by
  rw [pairedSpinColumnAverage_eq_integral_coreToL2]
  have hc : Convex ℝ (P₀ : Set (FullL2 2)) :=
    (pairedGaugeData.physicalSpace.restrictScalars ℝ).convex
  refine hc.integral_mem pairedGaugeData.physicalSpace_closed
    (Filter.Eventually.of_forall fun g : PairedRotationGroup => ?_)
    (pairedSmoothColumnOrbit_coreToL2_integrable η a)
  simp only [pairedSmoothColumnOrbit, _root_.map_sum, map_smul, pairedAmbientCoreAction_coreToL2]
  exact pairedGaugeData.physicalSpace.sum_mem fun b _ =>
    pairedGaugeData.physicalSpace.smul_mem _ (pairedRotationL2_core_mem_physical g (hη b))

#print axioms pairedSpinColumnAverage_mem_physical

end
end FCP.BFSSP3AuxHardyG18HBD52
