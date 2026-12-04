import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.C48C1A1c0OriginalS1JAxisGammaColorSum

/-!
Alternative focused diagnostic. Avoid restating the C48 complex
Fock-unitary axis covariance. Expand the original rotated axis
directly using the already qualified real-linear S1J gamma sum.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0B3ARotatedAxisDiagnostic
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

end
end FCP.BFSSHPCARTL0B3ARotatedAxisDiagnostic
