import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B3AR3OriginalPlaneColorSum

/-!
Evaluate the successful source CAR equality directly. Avoid
specializing a dependent operator-pair reversal theorem.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0C1EvaluatedCARDiagnostic
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V5
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSHPCARTL0AR6S
open FCP.BFSSHPCARTL0B3AR3

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- Unequal colors imply distinct literal original 48 Majorana labels,
regardless of whether the spin blocks coincide. -/
theorem crossColor_axis_CAR (j k : Fin 8) (s t : Fin 2)
    (b c : Fin 3) (hbc : b ≠ c) :
    sourceAxis j s b * sourceAxis k t c +
      sourceAxis k t c * sourceAxis j s b = (0 : Op) := by
  have hlabel : sourceBlockColorLabel (j,s) b ≠ sourceBlockColorLabel (k,t) c := by
    intro h
    have hp : ((j,s),b) = ((k,t),c) := sourceBlockColorLabel_injective h
    exact hbc (congrArg (fun p : RealSpinBlock × ColorLabel => p.2) hp)
  unfold sourceAxis
  rw [sourceGammaRealLinear_axis, sourceGammaRealLinear_axis]
  have hcar :
      sourceNormalizedGamma (sourceBlockColorLabel (j,s) b) *
        sourceNormalizedGamma (sourceBlockColorLabel (k,t) c) +
      sourceNormalizedGamma (sourceBlockColorLabel (k,t) c) *
        sourceNormalizedGamma (sourceBlockColorLabel (j,s) b) =
      (0 : ℂ) • (1 : Op) := by
    simpa only [ite_eq_right hlabel] using
      (sourceNormalizedGamma_pairwise_CAR
        (sourceBlockColorLabel (j,s) b) (sourceBlockColorLabel (k,t) c))
  exact hcar.trans (zero_smul ℂ (1 : Op))

#print axioms crossColor_axis_CAR

/-- Directly evaluate the source CAR equality. No specialization of
a theorem with operator arguments and a dependent CAR proof. -/
theorem crossColor_axis_CAR_eval (j k : Fin 8) (s t : Fin 2)
    (b c : Fin 3) (hbc : b ≠ c) (ψ : Fermion 2) :
    sourceAxis j s b (sourceAxis k t c ψ) +
      sourceAxis k t c (sourceAxis j s b ψ) = 0 := by
  have h := crossColor_axis_CAR j k s t b c hbc
  have heval := congrArg (fun T : Op => T ψ) h
  simpa only [add_apply, mul_apply_eq_comp, zero_apply] using heval

#print axioms crossColor_axis_CAR_eval

/-- Negate the evaluated pair before applying the scalar I. -/
theorem sourceAxis_reverse_eval (j k : Fin 8) (s t : Fin 2)
    (b c : Fin 3) (hbc : b ≠ c) (ψ : Fermion 2) :
    sourceAxis j s b (sourceAxis k t c ψ) =
      -(sourceAxis k t c (sourceAxis j s b ψ)) := by
  have h := crossColor_axis_CAR_eval j k s t b c hbc ψ
  exact (add_eq_zero_iff_eq_neg).mp h

#print axioms sourceAxis_reverse_eval

/-- Use the source-plane evaluation theorem already qualified in R3.
All sign operations now occur on individual Fock vectors. -/
theorem sourcePlane_crossColor_reverse_eval (j k : Fin 8) (s t : Fin 2)
    (b c : Fin 3) (hbc : b ≠ c) (ψ : Fermion 2) :
    sourcePlane j k s t b c ψ = -(sourcePlane k j t s c b ψ) := by
  have h := sourceAxis_reverse_eval j k s t b c hbc ψ
  calc
    _ = Complex.I • sourceAxis j s b (sourceAxis k t c ψ) :=
      sourcePlane_eval j k s t b c ψ
    _ = Complex.I • (-(sourceAxis k t c (sourceAxis j s b ψ))) :=
      congrArg (fun x : Fermion 2 => Complex.I • x) h
    _ = -(Complex.I • sourceAxis k t c (sourceAxis j s b ψ)) :=
      smul_neg Complex.I (sourceAxis k t c (sourceAxis j s b ψ))
    _ = _ := congrArg (fun x : Fermion 2 => -x)
      (sourcePlane_eval k j t s c b ψ).symm

#print axioms sourcePlane_crossColor_reverse_eval

/-- Recover the operator equality only after the pointwise proof. -/
theorem sourcePlane_crossColor_reverse (j k : Fin 8) (s t : Fin 2)
    (b c : Fin 3) (hbc : b ≠ c) :
    sourcePlane j k s t b c = -sourcePlane k j t s c b := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [neg_apply]
  exact sourcePlane_crossColor_reverse_eval j k s t b c hbc ψ

#print axioms sourcePlane_crossColor_reverse

end
end FCP.BFSSHPCARTL0C1EvaluatedCARDiagnostic
