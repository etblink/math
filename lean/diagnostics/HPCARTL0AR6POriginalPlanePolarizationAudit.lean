import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0AR6POriginalPlanePolarization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0AR6PIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSHPCARTL0AR6P

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- Distinct original-source consequence: reverse the order of
two normalized orthogonal real Majorana vectors. -/
theorem originalPlane_reverse_product (v w : Source48Vector)
    (hv : source48Quadratic v = 1) (hw : source48Quadratic w = 1)
    (hvw : source48Quadratic (v + w) = 2) :
    sourceGammaRealLinear w * sourceGammaRealLinear v =
      -(sourceGammaRealLinear v * sourceGammaRealLinear w) := by
  have hanti := originalPlane_pair_anticommute v w hv hw hvw
  apply (add_eq_zero_iff_eq_neg).mp
  rw [add_comm]
  exact hanti

#print axioms originalPlane_reverse_product

end
end FCP.BFSSHPCARTL0AR6PIndependent
