import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD49PointwiseHaarAverage

/-! Independent consumer of the pointwise average on the original SU(2) coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD49Independent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34
open FCP.BFSSP3AuxHardyG18HBD48 FCP.BFSSP3AuxHardyG18HBD49

theorem original_pointwise_column_average_memLp (η : SpinIndex → SmoothCore 2) (R : ℝ)
    (hη : ∀ (b : SpinIndex) (X : Boson 2), R < ‖X‖ → η b X = 0)
    (a : SpinIndex) :
    MemLp (pairedPointwiseColumnAverage η a) 2 (volume : Measure (Boson 2)) := by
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
  have hc : HasCompactSupport (pairedPointwiseColumnAverage η a) :=
    (isCompact_closedBall (0 : Boson 2) R).of_isClosed_subset isClosed_closure hs
  exact (pairedPointwiseColumnAverage_continuous η a).memLp_of_hasCompactSupport hc

#print axioms original_pointwise_column_average_memLp

end
end FCP.BFSSP3AuxHardyG18HBD49Independent
