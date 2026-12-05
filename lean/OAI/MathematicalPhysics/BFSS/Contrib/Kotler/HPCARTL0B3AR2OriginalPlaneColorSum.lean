import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B1R2OriginalPlaneAxisCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B2BOriginalEpsilonPairCovariance

/-!
ART-L0B3A R2: expand an ordered original normalized plane into the
two output-color sums. Keep Fock evaluation independent of the
source label map. Signed contraction and spin symmetrization follow.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0B3AR2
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

/-- Literal normalized source axis with an explicitly typed color domain. -/
def originalAxis (j : Fin 8) (s : Fin 2) (b : Fin 3) : Op :=
  sourceGammaRealLinear (sourceBlockColorAxis (j,s) b)

/-- Exact original adjoint coefficients, with the scalar interface
fixed before forming Fock scalar actions. -/
def originalColorCoeff (g : GaugeGroup 2) (B b : Fin 3) : ℂ :=
  (FCP.BFSSSU2GaugeG3A.adjointColorMatrix g B b : ℝ)

/-- The canonical original plane witness, with literal Fin 3 colors. -/
def originalColorPlane (j k : Fin 8) (s t : Fin 2)
    (b c : Fin 3) : Op :=
  originalPlaneWitness (sourceBlockColorAxis (j,s) b)
    (sourceBlockColorAxis (k,t) c)

/-- Evaluate the same canonical plane through the typed axis interface. -/
theorem originalColorPlane_eval (j k : Fin 8) (s t : Fin 2)
    (b c : Fin 3) (ψ : Fermion 2) :
    originalColorPlane j k s t b c ψ =
      Complex.I • originalAxis j s b (originalAxis k t c ψ) := by
  unfold originalColorPlane originalPlaneWitness originalAxis
  simp only [smul_apply, mul_apply_eq_comp]

#print axioms originalColorPlane_eval

/-- Original source covariance, with typed input/output colors and
coefficients rather than a nested semireducible source expression. -/
theorem originalAxis_covariant (g : GaugeGroup 2) (j : Fin 8)
    (s : Fin 2) (b : Fin 3) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (originalAxis j s b ψ) =
    ∑ B : Fin 3, originalColorCoeff g B b •
      originalAxis j s B (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) :=
  originalGaugeUnitary_sourceGammaAxis_covariant g j s b ψ

#print axioms originalAxis_covariant

/-- Ordered double-color expansion on the original carrier, without
elaborating large source operators under nested finite sums. -/
theorem originalPlane_axes_color_sum
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (b c : Fin 3) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (originalColorPlane j k s t b c ψ) =
    ∑ B : Fin 3, ∑ C : Fin 3,
      (originalColorCoeff g B b * originalColorCoeff g C c) •
        originalColorPlane j k s t B C
          (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) := by
  let U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2 :=
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
  simp only [originalColorPlane_eval]
  exact planePair_eval_color_sum U (originalAxis j s)
    (originalAxis k t) (originalColorCoeff g)
    (originalAxis_covariant g j s) (originalAxis_covariant g k t) b c ψ

#print axioms originalPlane_axes_color_sum

end
end FCP.BFSSHPCARTL0B3AR2
