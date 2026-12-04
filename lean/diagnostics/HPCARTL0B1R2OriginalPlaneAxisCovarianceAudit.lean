import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B1R2OriginalPlaneAxisCovariance

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0B1R2Independent
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V5
open FCP.BFSSHPCARTL0AR6S
open FCP.BFSSHPCARTL0B1R2

set_option maxRecDepth 2048 in
/-- Distinct consequence: the actual gauge action preserves the norm
of an ordered original-axis witness applied to a Fock vector. -/
theorem originalGaugeUnitary_plane_axes_norm
    (q : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (A B : ColorIndex 2) (ψ : Fermion 2) :
    ‖originalPlaneWitness
      ((FCP.BFSSSU2PhysicalDomainS1J.sourceRealMajoranaMatrix q).mulVec
        (sourceBlockColorAxis (j,s) A))
      ((FCP.BFSSSU2PhysicalDomainS1J.sourceRealMajoranaMatrix q).mulVec
        (sourceBlockColorAxis (k,t) B))
      (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom q ψ)‖ =
    ‖originalPlaneWitness (sourceBlockColorAxis (j,s) A)
      (sourceBlockColorAxis (k,t) B) ψ‖ := by
  rw [← originalGaugeUnitary_plane_axes_forward q j k s t A B ψ]
  exact LinearIsometryEquiv.norm_map
    (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom q) _

#print axioms originalGaugeUnitary_plane_axes_norm

end
end FCP.BFSSHPCARTL0B1R2Independent
