import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0AR6IR2OriginalPlaneInvolution

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0AR6IR2R2Independent
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V0
open FCP.BFSSHPCARTL0AR6S
open FCP.BFSSHPCARTL0AR6IR2R2

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- Distinct downstream consequence consuming both qualified Hermiticity
and the new square identity, on the actual original carrier. -/
theorem originalPlaneWitness_star_mul_self (v w : Source48Vector)
    (hv : source48Quadratic v = 1) (hw : source48Quadratic w = 1)
    (hvw : source48Quadratic (v + w) = 2) :
    star (originalPlaneWitness v w) * originalPlaneWitness v w = (1 : Op) := by
  rw [originalPlaneWitness_selfAdjoint v w hv hw hvw]
  exact originalPlaneWitness_sq_one v w hv hw hvw

#print axioms originalPlaneWitness_star_mul_self

end
end FCP.BFSSHPCARTL0AR6IR2R2Independent
