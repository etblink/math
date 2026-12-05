import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0AR6POriginalPlanePolarization
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2BFSSSource48FockGammaSelfAdjointProbe

/-!
ART-L0A R6S: original normalized plane witness self-adjointness.
Reuse the qualified R6P polarization, keep coefficient-independent
operator identities on the actual Fock carrier, then bind source vectors.
The involution and gauge covariance are separate obligations.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0AR6S
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V0
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSSource48FockGammaSelfAdjoint
open FCP.BFSSHPCARTL0AR6P

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- A coefficient-independent identity on the actual Fock operator carrier. -/
theorem operatorPair_plane_selfAdjoint (a b : Op)
    (ha : star a = a) (hb : star b = b)
    (hanti : a * b + b * a = 0) :
    star (Complex.I • (a * b)) = Complex.I • (a * b) := by
  have hswap : b * a = -(a * b) := by
    apply (add_eq_zero_iff_eq_neg).mp
    rw [add_comm]
    exact hanti
  have hi : star Complex.I = -Complex.I := by simp
  rw [star_smul, star_mul, hb, ha, hi, hswap]
  simp

#print axioms operatorPair_plane_selfAdjoint

/-- The original normalized Majorana plane observable. -/
def originalPlaneWitness (v w : Source48Vector) : Op :=
  Complex.I • (sourceGammaRealLinear v * sourceGammaRealLinear w)

set_option maxRecDepth 2048 in
/-- Physical Fock self-adjointness, not the Clifford generator star convention. -/
theorem originalPlaneWitness_selfAdjoint (v w : Source48Vector)
    (hv : source48Quadratic v = 1) (hw : source48Quadratic w = 1)
    (hvw : source48Quadratic (v + w) = 2) :
    star (originalPlaneWitness v w) = originalPlaneWitness v w := by
  unfold originalPlaneWitness
  apply operatorPair_plane_selfAdjoint
  · exact (sourceGammaRealLinear_selfAdjoint v).star_eq
  · exact (sourceGammaRealLinear_selfAdjoint w).star_eq
  · exact originalPlane_pair_anticommute v w hv hw hvw

#print axioms originalPlaneWitness_selfAdjoint

end
end FCP.BFSSHPCARTL0AR6S
