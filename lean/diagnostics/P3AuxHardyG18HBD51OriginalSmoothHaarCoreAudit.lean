import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD51SmoothHaarAverage
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD50PointwiseHaarL2

/-! Construct the original smooth-core representative and check its full-L² identification. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD51Independent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2 coreToL2_ae)
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34
open FCP.BFSSP3AuxHardyG18HBD47 FCP.BFSSP3AuxHardyG18HBD48
open FCP.BFSSP3AuxHardyG18HBD49 FCP.BFSSP3AuxHardyG18HBD50 FCP.BFSSP3AuxHardyG18HBD51

theorem original_pointwise_column_average_smoothCore (η : SpinIndex → SmoothCore 2) (R : ℝ)
    (hη : ∀ (b : SpinIndex) (X : Boson 2), R < ‖X‖ → η b X = 0)
    (a : SpinIndex) :
    ∃ φ : SmoothCore 2,
      (∀ X : Boson 2, φ X = pairedPointwiseColumnAverage η a X) ∧
      tsupport (φ : Boson 2 → Fermion 2) ⊆ Metric.closedBall 0 R ∧
      coreToL2 φ = pairedSpinColumnAverage (fun b => coreToL2 (η b)) a := by
  have hzero (X : Boson 2) (hX : R < ‖X‖) : pairedPointwiseColumnAverage η a X = 0 := by
    unfold pairedPointwiseColumnAverage
    calc
      _ = ∫ _ : PairedRotationGroup, (0 : Fermion 2) ∂pairedRotationHaar := by
        apply integral_congr_ae
        filter_upwards with g
        exact pairedSmoothColumnOrbit_eq_zero_outside η R hη g a X hX
      _ = _ := by simp
  have hs : tsupport (pairedPointwiseColumnAverage η a) ⊆ Metric.closedBall 0 R := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro X hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hX => hx (hzero X hX)
  let φ : SmoothCore 2 :=
    { toFun := pairedPointwiseColumnAverage η a
      contDiff' := pairedPointwiseColumnAverage_contDiff η a
      hasCompactSupport' :=
        (isCompact_closedBall (0 : Boson 2) R).of_isClosed_subset isClosed_closure hs
      tsupport_subset' := by intro X hX; trivial }
  refine ⟨φ, fun _ => rfl, hs, Lp.ext ?_⟩
  exact (coreToL2_ae φ).trans (pairedSpinColumnAverage_ae_eq_pointwise η R hη a).symm

#print axioms original_pointwise_column_average_smoothCore

end
end FCP.BFSSP3AuxHardyG18HBD51Independent
