import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD56JointGraphHaarEstimate
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD57JointGraphHaarRepresentatives
import diagnostics.P3AuxHardyG18HBD52OriginalInvariantHaarCoreAudit

/-! Transfer a simultaneous seed tolerance to literal smooth invariant-core graph pairs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD57Independent
noncomputable section
open OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AU
open FCP.BFSSP3AuxHardyG18HBD21 FCP.BFSSP3AuxHardyG18HBD31
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34
open FCP.BFSSP3AuxHardyG18HBD47 FCP.BFSSP3AuxHardyG18HBD49
open FCP.BFSSP3AuxHardyG18HBD52Independent
open FCP.BFSSP3AuxHardyG18HBD55 FCP.BFSSP3AuxHardyG18HBD56 FCP.BFSSP3AuxHardyG18HBD57
open scoped BigOperators Matrix.Norms.L2Operator

set_option maxHeartbeats 800000 in
theorem original_smooth_haar_columns_near_intertwining_graph
    (η : SpinIndex → pairedGaugeData.invariantCore) (R : ℝ)
    (hη : ∀ (b : SpinIndex) (X : Boson 2), R < ‖X‖ → (η b).val X = 0)
    (p : SpinIndex → PairedGraphCarrier)
    (hp : ∀ b, p b ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData)
    (hfix : ∀ (g : PairedRotationGroup) (a : SpinIndex),
      pairedRotationAction g (p a).1 =
        ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g : RotationAmbient) b a) : ℂ) • (p b).1)
    {δ : ℝ}
    (hnear : dist (fun b => (coreToL2 (η b).val, pairedAlgebraData.chargeVector (η b).val)) p <
      δ / 256) :
    ∃ φ : SpinIndex → pairedGaugeData.invariantCore,
      (∀ (a : SpinIndex) (X : Boson 2),
        (φ a).val X = pairedPointwiseColumnAverage (fun b => (η b).val) a X) ∧
      (∀ a, tsupport ((φ a).val : Boson 2 → Fermion 2) ⊆ Metric.closedBall 0 R) ∧
      (∀ (g : PairedRotationGroup) (a : SpinIndex),
        pairedRotationAction g (coreToL2 (φ a).val) =
          ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g : RotationAmbient) b a) : ℂ) •
            coreToL2 (φ b).val) ∧
      ∀ a, dist (coreToL2 (φ a).val, pairedAlgebraData.chargeVector (φ a).val) (p a) < δ := by
  have hrep (a : SpinIndex) := original_pointwise_column_average_invariantCore η R hη a
  choose φ hpoint hsupport hL2 hGauge using hrep
  let seed : SpinIndex → PairedGraphCarrier := fun b =>
    (coreToL2 (η b).val, pairedAlgebraData.chargeVector (η b).val)
  have hsize : 256 * dist seed p < δ := by
    have hb := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mp hnear
    simpa only [mul_comm] using hb
  refine ⟨φ, hpoint, hsupport, ?_, ?_⟩
  · intro g a
    simpa only [hL2] using pairedSpinColumnAverage_intertwines (fun b => coreToL2 (η b).val) g a
  · intro a
    have hpair : pairedGraphColumnAverage seed a =
        (coreToL2 (φ a).val, pairedAlgebraData.chargeVector (φ a).val) :=
      pairedGraphColumnAverage_eq_core_pair η (φ a) a (hL2 a)
    have htarget := pairedGraphColumnAverage_eq_self_of_input_intertwines p hp hfix a
    have hdist := (pairedGraphColumnAverage_dist_le seed p a).trans_lt hsize
    simpa only [hpair, htarget] using hdist

#print axioms original_smooth_haar_columns_near_intertwining_graph
end
end FCP.BFSSP3AuxHardyG18HBD57Independent
