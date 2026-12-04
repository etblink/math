import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD56JointGraphHaarEstimate

/-! Independent coordinates of the original graph average estimate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD56Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD55 FCP.BFSSP3AuxHardyG18HBD56

theorem original_graph_average_input_and_outputs_dist_le
    (p q : SpinIndex → FullL2 2 × (SpinIndex → FullL2 2)) (a : SpinIndex) :
    dist (pairedGraphColumnAverage p a).1 (pairedGraphColumnAverage q a).1 ≤ 256 * dist p q ∧
      ∀ b : SpinIndex, dist ((pairedGraphColumnAverage p a).2 b)
        ((pairedGraphColumnAverage q a).2 b) ≤ 256 * dist p q := by
  have h := pairedGraphColumnAverage_dist_le p q a
  rw [dist_eq_norm] at h
  let d := pairedGraphColumnAverage p a - pairedGraphColumnAverage q a
  constructor
  · rw [dist_eq_norm]
    exact (norm_fst_le d).trans h
  · intro b
    rw [dist_eq_norm]
    exact ((norm_le_pi_norm d.2 b).trans (norm_snd_le d)).trans h

#print axioms original_graph_average_input_and_outputs_dist_le
end
end FCP.BFSSP3AuxHardyG18HBD56Independent
