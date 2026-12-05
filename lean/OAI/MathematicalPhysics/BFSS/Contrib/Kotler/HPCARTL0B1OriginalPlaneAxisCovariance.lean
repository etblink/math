import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0AR6IR2OriginalPlaneInvolution
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.C48C1A1d0OriginalGaugeUnitaryS1JAxisIntertwiner

/-!
ART-L0B1: exact ordered-axis plane witness covariance.
Compose qualified C48 axis intertwining on the original Fock carrier.
Do not reopen the failed full-vector TDC1A construction.
The signed epsilon contraction is a later separate atom.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0B1
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V0
open FCP.BFSSS1V5
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSHPCARTL0AR6S
open FCP.BFSSC48C1A1d0OriginalGaugeUnitaryS1JAxisIntertwiner

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- Coefficient-independent composition on the genuine Fock carrier. -/
theorem plane_intertwine_eval
    (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2) (a b a' b' : Op)
    (ha : ∀ ψ : Fermion 2, U (a ψ) = a' (U ψ))
    (hb : ∀ ψ : Fermion 2, U (b ψ) = b' (U ψ))
    (ψ : Fermion 2) :
    U (Complex.I • (a (b ψ))) = Complex.I • (a' (b' (U ψ))) := by
  calc
    U (Complex.I • (a (b ψ))) = Complex.I • U (a (b ψ)) :=
      map_smul U Complex.I (a (b ψ))
    _ = Complex.I • (a' (U (b ψ))) := by rw [ha (b ψ)]
    _ = Complex.I • (a' (b' (U ψ))) := by rw [hb ψ]

#print axioms plane_intertwine_eval

set_option maxRecDepth 2048 in
/-- The original G4E unitary transports the already defined plane witness
on a literal ordered pair of original S1J source axes. -/
theorem originalGaugeUnitary_plane_axes_forward
    (q : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (A B : ColorIndex 2) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom q
      (originalPlaneWitness (sourceBlockColorAxis (j,s) A)
        (sourceBlockColorAxis (k,t) B) ψ) =
    originalPlaneWitness
      ((FCP.BFSSSU2PhysicalDomainS1J.sourceRealMajoranaMatrix q).mulVec
        (sourceBlockColorAxis (j,s) A))
      ((FCP.BFSSSU2PhysicalDomainS1J.sourceRealMajoranaMatrix q).mulVec
        (sourceBlockColorAxis (k,t) B))
      (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom q ψ) := by
  unfold originalPlaneWitness
  simp only [smul_apply, ContinuousLinearMap.mul_apply]
  apply plane_intertwine_eval
  · intro φ
    exact originalGaugeUnitary_S1J_gamma_axis_forward q j s A φ
  · intro φ
    exact originalGaugeUnitary_S1J_gamma_axis_forward q k t B φ

#print axioms originalGaugeUnitary_plane_axes_forward

end
end FCP.BFSSHPCARTL0B1
