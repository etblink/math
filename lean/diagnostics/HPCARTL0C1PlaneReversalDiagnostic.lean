import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B3AR3OriginalPlaneColorSum

/-!
Isolate original cross-color plane reversal through the qualified
pointwise sourcePlane_eval interface. No unfolding of the source plane.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0C1PlaneReversalDiagnostic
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

/-- Separate the sign algebra from concrete source reduction. -/
theorem operatorPair_plane_reverse (a b : Op) (h : a * b + b * a = 0) :
    Complex.I • (a * b) = -(Complex.I • (b * a)) := by
  have hs : a * b = -(b * a) := (add_eq_zero_iff_eq_neg).mp h
  calc
    _ = Complex.I • (-(b * a)) :=
      congrArg (fun T : Op => Complex.I • T) hs
    _ = _ := smul_neg Complex.I (b * a)

#print axioms operatorPair_plane_reverse

/-- Evaluate the known operator CAR on a single vector before
the source specialization. -/
theorem operatorPair_reverse_eval (a b : Op) (h : a * b + b * a = 0)
    (ψ : Fermion 2) :
    Complex.I • a (b ψ) = -(Complex.I • b (a ψ)) := by
  have hplane := operatorPair_plane_reverse a b h
  have heval := congrArg (fun T : Op => T ψ) hplane
  simpa only [smul_apply, mul_apply_eq_comp, neg_apply] using heval

#print axioms operatorPair_reverse_eval

/-- Reuse the qualified source plane evaluation; no conversion between
unfolded and wrapped source Clifford operator products. -/
theorem sourcePlane_crossColor_reverse_eval (j k : Fin 8) (s t : Fin 2)
    (b c : Fin 3) (hbc : b ≠ c) (ψ : Fermion 2) :
    sourcePlane j k s t b c ψ = -(sourcePlane k j t s c b ψ) := by
  calc
    _ = Complex.I • sourceAxis j s b (sourceAxis k t c ψ) :=
      sourcePlane_eval j k s t b c ψ
    _ = -(Complex.I • sourceAxis k t c (sourceAxis j s b ψ)) :=
      operatorPair_reverse_eval (sourceAxis j s b) (sourceAxis k t c)
        (crossColor_axis_CAR j k s t b c hbc) ψ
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
end FCP.BFSSHPCARTL0C1PlaneReversalDiagnostic
