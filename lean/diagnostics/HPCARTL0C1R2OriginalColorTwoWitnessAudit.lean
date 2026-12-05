import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0C1R2OriginalColorTwoWitness

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0C1R2Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSHPCARTL0B3AR3
open FCP.BFSSHPCARTL0B3BR2
open FCP.BFSSHPCARTL0C1R2

theorem signedWitness_two_diagonal (j : Fin 8) (s : Fin 2) :
    sourceSignedWitness j j s s (2 : Fin 3) =
      sourcePlane j j s s (0 : Fin 3) (1 : Fin 3) := by
  rw [signedWitness_two, ← two_smul ℂ
    (sourcePlane j j s s (0 : Fin 3) (1 : Fin 3)), smul_smul]
  norm_num

#print axioms signedWitness_two_diagonal

end
end FCP.BFSSHPCARTL0C1R2Independent
