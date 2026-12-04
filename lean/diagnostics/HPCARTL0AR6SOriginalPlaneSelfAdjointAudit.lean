import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0AR6SOriginalPlaneSelfAdjoint

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0AR6SIndependent
noncomputable section

open FCP.BFSSS1V0
open FCP.BFSSHPCARTL0AR6S

/-- Independent downstream consequence on the actual original plane:
its square is Hermitian, without assuming that it equals the identity. -/
theorem originalPlaneWitness_square_selfAdjoint (v w : Source48Vector)
    (hv : source48Quadratic v = 1) (hw : source48Quadratic w = 1)
    (hvw : source48Quadratic (v + w) = 2) :
    star (originalPlaneWitness v w * originalPlaneWitness v w) =
      originalPlaneWitness v w * originalPlaneWitness v w := by
  have h := originalPlaneWitness_selfAdjoint v w hv hw hvw
  simp only [star_mul, h]

#print axioms originalPlaneWitness_square_selfAdjoint

end
end FCP.BFSSHPCARTL0AR6SIndependent
