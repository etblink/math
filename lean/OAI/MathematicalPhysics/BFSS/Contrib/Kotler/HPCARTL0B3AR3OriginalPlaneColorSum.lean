import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.C48C1A1c0OriginalS1JAxisGammaColorSum
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B1R2OriginalPlaneAxisCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B2BOriginalEpsilonPairCovariance

/-!
ART-L0B3A R3. Retain the green rotated-axis proof bodies. Avoid restating the C48 complex
Fock-unitary axis covariance. Expand the original rotated axis
directly using the already qualified real-linear S1J gamma sum.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0B3AR3
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V5
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSC48C1A1c0OriginalS1JAxisGammaColorSum

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

def sourceAxis (j : Fin 8) (s : Fin 2) (b : ColorIndex 2) : Op :=
  sourceGammaRealLinear (sourceBlockColorAxis (j,s) b)

def sourceRealCoeff (g : GaugeGroup 2) (B b : ColorIndex 2) : ℝ :=
  FCP.BFSSSU2GaugeG3A.adjointColorMatrix g B b

def rotatedAxis (g : GaugeGroup 2) (j : Fin 8) (s : Fin 2)
    (b : ColorIndex 2) : Op :=
  sourceGammaRealLinear
    ((FCP.BFSSSU2PhysicalDomainS1J.sourceRealMajoranaMatrix g).mulVec
      (sourceBlockColorAxis (j,s) b))

/-- Probe O: operator-level expansion without unitary or evaluation.
Use the established S1J donor's exact real coefficient carrier. -/
theorem rotatedAxis_eq_real_sum (g : GaugeGroup 2) (j : Fin 8)
    (s : Fin 2) (b : ColorIndex 2) :
    rotatedAxis g j s b =
      ∑ B : ColorIndex 2, sourceRealCoeff g B b • sourceAxis j s B := by
  unfold rotatedAxis sourceRealCoeff sourceAxis
  rw [originalS1J_axis_gamma_color_sum]

#print axioms rotatedAxis_eq_real_sum

/-- Probe E: evaluate the real-linear expansion before any product
or gauge unitary is introduced. -/
theorem rotatedAxis_eval_real_sum (g : GaugeGroup 2) (j : Fin 8)
    (s : Fin 2) (b : ColorIndex 2) (ψ : Fermion 2) :
    rotatedAxis g j s b ψ =
      ∑ B : ColorIndex 2,
        sourceRealCoeff g B b • sourceAxis j s B ψ := by
  rw [rotatedAxis_eq_real_sum]
  simp only [sum_apply, smul_apply]

#print axioms rotatedAxis_eval_real_sum

/-- Probe C: cast the already evaluated coefficient only at the
typed scalar interface, following C48-1A1d0. -/
theorem rotatedAxis_eval_complex_sum (g : GaugeGroup 2) (j : Fin 8)
    (s : Fin 2) (b : ColorIndex 2) (ψ : Fermion 2) :
    rotatedAxis g j s b ψ =
      ∑ B : ColorIndex 2,
        (sourceRealCoeff g B b : ℂ) • sourceAxis j s B ψ := by
  simp only [Complex.coe_smul]
  exact rotatedAxis_eval_real_sum g j s b ψ

#print axioms rotatedAxis_eval_complex_sum


open FCP.BFSSHPCARTL0AR6S
open FCP.BFSSHPCARTL0B1R2

/-- Expand an ordered pair of already evaluated operators on the actual
Fock carrier. No unitary, source coefficients or source label conversions. -/
theorem planeProduct_eval_color_sum
    (a d : ColorIndex 2 → Op) (A D : Op)
    (r q : ColorIndex 2 → ℂ)
    (ha : ∀ φ : Fermion 2, A φ = ∑ B : ColorIndex 2, r B • a B φ)
    (hd : ∀ φ : Fermion 2, D φ = ∑ C : ColorIndex 2, q C • d C φ)
    (ψ : Fermion 2) :
    Complex.I • A (D ψ) =
      ∑ B : ColorIndex 2, ∑ C : ColorIndex 2,
        (r B * q C) • (Complex.I • a B (d C ψ)) := by
  calc
    _ = Complex.I • (∑ B : ColorIndex 2, r B • a B (D ψ)) :=
      congrArg (fun v : Fermion 2 => Complex.I • v) (ha (D ψ))
    _ = Complex.I • (∑ B : ColorIndex 2,
        r B • a B (∑ C : ColorIndex 2, q C • d C ψ)) := by
      rw [hd ψ]
    _ = _ := by
      simp only [map_sum, map_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro C _
      simp only [smul_smul]
      exact congrArg (fun z : ℂ => z • a B (d C ψ)) (by ring)

#print axioms planeProduct_eval_color_sum

/-- Canonical original plane on the source color carrier. -/
def sourcePlane (j k : Fin 8) (s t : Fin 2)
    (b c : ColorIndex 2) : Op :=
  originalPlaneWitness (sourceBlockColorAxis (j,s) b)
    (sourceBlockColorAxis (k,t) c)

/-- Canonical original plane on the literal S1J-rotated axes. -/
def rotatedPlane (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (b c : ColorIndex 2) : Op :=
  originalPlaneWitness
    ((FCP.BFSSSU2PhysicalDomainS1J.sourceRealMajoranaMatrix g).mulVec
      (sourceBlockColorAxis (j,s) b))
    ((FCP.BFSSSU2PhysicalDomainS1J.sourceRealMajoranaMatrix g).mulVec
      (sourceBlockColorAxis (k,t) c))

theorem sourcePlane_eval (j k : Fin 8) (s t : Fin 2)
    (b c : ColorIndex 2) (ψ : Fermion 2) :
    sourcePlane j k s t b c ψ =
      Complex.I • sourceAxis j s b (sourceAxis k t c ψ) := by
  unfold sourcePlane originalPlaneWitness sourceAxis
  simp only [smul_apply, mul_apply_eq_comp]

#print axioms sourcePlane_eval

theorem rotatedPlane_eval (g : GaugeGroup 2) (j k : Fin 8)
    (s t : Fin 2) (b c : ColorIndex 2) (ψ : Fermion 2) :
    rotatedPlane g j k s t b c ψ =
      Complex.I • rotatedAxis g j s b (rotatedAxis g k t c ψ) := by
  unfold rotatedPlane originalPlaneWitness rotatedAxis
  simp only [smul_apply, mul_apply_eq_comp]

#print axioms rotatedPlane_eval

/-- Expand the rotated plane independently of any gauge unitary. -/
theorem rotatedPlane_eval_color_sum
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (b c : ColorIndex 2) (ψ : Fermion 2) :
    rotatedPlane g j k s t b c ψ =
    ∑ B : ColorIndex 2, ∑ C : ColorIndex 2,
      ((sourceRealCoeff g B b : ℂ) * (sourceRealCoeff g C c : ℂ)) •
        sourcePlane j k s t B C ψ := by
  simp only [rotatedPlane_eval, sourcePlane_eval]
  exact planeProduct_eval_color_sum (sourceAxis j s) (sourceAxis k t)
    (rotatedAxis g j s b) (rotatedAxis g k t c)
    (fun B => (sourceRealCoeff g B b : ℂ))
    (fun C => (sourceRealCoeff g C c : ℂ))
    (rotatedAxis_eval_complex_sum g j s b)
    (rotatedAxis_eval_complex_sum g k t c) ψ

#print axioms rotatedPlane_eval_color_sum

set_option maxRecDepth 2048 in
/-- Reuse the already qualified plane transport, without color sums. -/
theorem sourcePlane_forward
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (b c : ColorIndex 2) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (sourcePlane j k s t b c ψ) =
      rotatedPlane g j k s t b c
        (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) := by
  unfold sourcePlane rotatedPlane
  exact originalGaugeUnitary_plane_axes_forward g j k s t b c ψ

#print axioms sourcePlane_forward

/-- A typed scalar coefficient/operator interface keeps the final
transport join separate from the finite sum expansion. -/
theorem originalPlane_axes_color_sum
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (b c : ColorIndex 2) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (sourcePlane j k s t b c ψ) =
    ∑ B : ColorIndex 2, ∑ C : ColorIndex 2,
      ((sourceRealCoeff g B b : ℂ) * (sourceRealCoeff g C c : ℂ)) •
        sourcePlane j k s t B C
          (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) := by
  calc
    _ = rotatedPlane g j k s t b c
          (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) :=
      sourcePlane_forward g j k s t b c ψ
    _ = _ := rotatedPlane_eval_color_sum g j k s t b c
      (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ)

#print axioms originalPlane_axes_color_sum

end
end FCP.BFSSHPCARTL0B3AR3
