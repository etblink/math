import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B2BOriginalEpsilonPairCovariance

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0B2BIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSHPCARTL0B2B

/-- Literal reversed output pair (2,1) tests the index orientation and
the signed coefficient -R(0,a) of the original adjoint action. -/
theorem originalAdjoint_epsilonPair_reversed (g : GaugeGroup 2)
    (a : ColorIndex 2) :
    (∑ b : ColorIndex 2, ∑ c : ColorIndex 2,
      FCP.BFSSSU2.epsilon3 a b c *
        FCP.BFSSSU2GaugeG3A.adjointColorMatrix g (2 : Fin 3) b *
        FCP.BFSSSU2GaugeG3A.adjointColorMatrix g (1 : Fin 3) c) =
    -FCP.BFSSSU2GaugeG3A.adjointColorMatrix g (0 : Fin 3) a := by
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    FCP.BFSSSU2GaugeG3A.adjointColorMatrix g
  have h := originalAdjoint_epsilonPair g a (2 : Fin 3) (1 : Fin 3)
  change (∑ b : Fin 3, ∑ c : Fin 3,
    FCP.BFSSSU2.epsilon3 a b c * R 2 b * R 1 c) =
    ∑ A : Fin 3, R A a * FCP.BFSSSU2.epsilon3 A 2 1 at h
  change (∑ b : Fin 3, ∑ c : Fin 3,
    FCP.BFSSSU2.epsilon3 a b c * R 2 b * R 1 c) = -R 0 a
  calc
    _ = ∑ A : Fin 3, R A a * FCP.BFSSSU2.epsilon3 A 2 1 := h
    _ = -R 0 a := by simp [Fin.sum_univ_three, FCP.BFSSSU2.epsilon3]

#print axioms originalAdjoint_epsilonPair_reversed

end
end FCP.BFSSHPCARTL0B2BIndependent
