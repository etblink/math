import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B2AR2OriginalSignedColorCovariance

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0B2AR3Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSHPCARTL0B2AR2

/-- Independent signed control: reverse the first two input colors.
The transformed epsilon contraction must be negative one. -/
theorem originalAdjoint_epsilonTriple_reversed (g : GaugeGroup 2) :
    (∑ a : ColorIndex 2, ∑ b : ColorIndex 2, ∑ c : ColorIndex 2,
      FCP.BFSSSU2.epsilon3 a b c *
        FCP.BFSSSU2GaugeG3A.adjointColorMatrix g a (1 : Fin 3) *
        FCP.BFSSSU2GaugeG3A.adjointColorMatrix g b (0 : Fin 3) *
        FCP.BFSSSU2GaugeG3A.adjointColorMatrix g c (2 : Fin 3)) = -1 := by
  exact originalAdjoint_epsilonTriple g (1 : Fin 3) (0 : Fin 3) (2 : Fin 3)

#print axioms originalAdjoint_epsilonTriple_reversed

end
end FCP.BFSSHPCARTL0B2AR3Independent
