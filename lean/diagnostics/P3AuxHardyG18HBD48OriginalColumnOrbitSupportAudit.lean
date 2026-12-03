import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD48SmoothColumnOrbit

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD48Independent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD48

theorem original_pointwise_column_average_eq_zero_outside
    (η : SpinIndex → SmoothCore 2) (R : ℝ)
    (hη : ∀ (b : SpinIndex) (X : Boson 2), R < ‖X‖ → η b X = 0)
    (a : SpinIndex) (X : Boson 2) (hX : R < ‖X‖) :
    (∫ g, pairedSmoothColumnOrbit η g a X ∂pairedRotationHaar) = 0 := by
  calc
    _ = ∫ _ : PairedRotationGroup, (0 : Fermion 2) ∂pairedRotationHaar := by
      apply integral_congr_ae
      filter_upwards with g
      exact pairedSmoothColumnOrbit_eq_zero_outside η R hη g a X hX
    _ = _ := by simp

#print axioms original_pointwise_column_average_eq_zero_outside
end
end FCP.BFSSP3AuxHardyG18HBD48Independent
