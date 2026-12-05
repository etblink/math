import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B1R2OriginalPlaneAxisCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B2BOriginalEpsilonPairCovariance

/-!
ART-L0B3A: expand an ordered original normalized plane into the
two output-color sums. Keep Fock evaluation independent of the
source label map. Signed contraction and spin symmetrization follow.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0B3A
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V5
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSHPCARTL0AR6S
open FCP.BFSSC48C1A1aOriginalGaugeFockMajoranaAxisCovariance

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- Ordered product transport on the genuine Fock carrier, with
independent input colors and an arbitrary scalar coefficient array. -/
theorem planePair_eval_color_sum
    (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2)
    (a d : Fin 3 → Op) (R : Fin 3 → Fin 3 → ℂ)
    (ha : ∀ b : Fin 3, ∀ ψ : Fermion 2,
      U (a b ψ) = ∑ B : Fin 3, R B b • a B (U ψ))
    (hd : ∀ c : Fin 3, ∀ ψ : Fermion 2,
      U (d c ψ) = ∑ C : Fin 3, R C c • d C (U ψ))
    (b c : Fin 3) (ψ : Fermion 2) :
    U (Complex.I • (a b (d c ψ))) =
      ∑ B : Fin 3, ∑ C : Fin 3,
        (R B b * R C c) • (Complex.I • a B (d C (U ψ))) := by
  calc
    _ = Complex.I • U (a b (d c ψ)) :=
      map_smul U Complex.I (a b (d c ψ))
    _ = Complex.I • (∑ B : Fin 3, R B b • a B (U (d c ψ))) :=
      congrArg (fun v : Fermion 2 => Complex.I • v) (ha b (d c ψ))
    _ = Complex.I • (∑ B : Fin 3,
        R B b • a B (∑ C : Fin 3, R C c • d C (U ψ))) := by
      rw [hd c ψ]
    _ = _ := by
      simp only [map_sum, map_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro C _
      simp only [smul_smul]
      exact congrArg (fun z : ℂ => z • a B (d C (U ψ))) (by ring)

#print axioms planePair_eval_color_sum

set_option maxRecDepth 2048 in
/-- Literal normalized source axes and the genuine G4E gauge unitary,
not a stand-in Clifford representation. -/
theorem originalPlane_axes_color_sum
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (b c : ColorIndex 2) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (originalPlaneWitness (sourceBlockColorAxis (j,s) b)
        (sourceBlockColorAxis (k,t) c) ψ) =
      ∑ B : ColorIndex 2, ∑ C : ColorIndex 2,
        ((FCP.BFSSSU2GaugeG3A.adjointColorMatrix g B b : ℂ) *
          (FCP.BFSSSU2GaugeG3A.adjointColorMatrix g C c : ℂ)) •
          originalPlaneWitness (sourceBlockColorAxis (j,s) B)
            (sourceBlockColorAxis (k,t) C)
            (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) := by
  let U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2 :=
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
  let a : Fin 3 → Op := fun B =>
    sourceGammaRealLinear (sourceBlockColorAxis (j,s) B)
  let d : Fin 3 → Op := fun C =>
    sourceGammaRealLinear (sourceBlockColorAxis (k,t) C)
  let R : Fin 3 → Fin 3 → ℂ := fun B A =>
    (FCP.BFSSSU2GaugeG3A.adjointColorMatrix g B A : ℂ)
  have ha (A : Fin 3) (φ : Fermion 2) :
      U (a A φ) = ∑ B : Fin 3, R B A • a B (U φ) :=
    originalGaugeUnitary_sourceGammaAxis_covariant g j s A φ
  have hd (A : Fin 3) (φ : Fermion 2) :
      U (d A φ) = ∑ C : Fin 3, R C A • d C (U φ) :=
    originalGaugeUnitary_sourceGammaAxis_covariant g k t A φ
  simp only [originalPlaneWitness, smul_apply, mul_apply_eq_comp]
  exact planePair_eval_color_sum U a d R ha hd b c ψ

#print axioms originalPlane_axes_color_sum

end
end FCP.BFSSHPCARTL0B3A
