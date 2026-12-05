import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B3BR2OriginalSignedWitnessCovariance

/-!
ART-L0C1: specialize the signed witness to color two and remove the
redundant reversed planes by original cross-color Clifford CAR.
The charged complex polarization across colors 0 and 1 follows later.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0C1
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V5
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSHPCARTL0AR6S
open FCP.BFSSHPCARTL0B3AR3
open FCP.BFSSHPCARTL0B3BR2

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- Scalar orientation isolated from concrete Fock operator definitions. -/
theorem epsilonTwo_sum (P : Fin 3 → Fin 3 → Op) :
    (∑ b : Fin 3, ∑ c : Fin 3,
      ((FCP.BFSSSU2.epsilon3 (2 : Fin 3) b c : ℝ) : ℂ) • P b c) =
    P 0 1 - P 1 0 := by
  simp [Fin.sum_univ_three, FCP.BFSSSU2.epsilon3, sub_eq_add_neg]

#print axioms epsilonTwo_sum

/-- Literal original ordered witness at color two, before using CAR. -/
theorem orderedWitness_two (j k : Fin 8) (s t : Fin 2) :
    orderedWitness j k s t (2 : Fin 3) =
      sourcePlane j k s t (0 : Fin 3) (1 : Fin 3) -
      sourcePlane j k s t (1 : Fin 3) (0 : Fin 3) := by
  unfold orderedWitness epsilonCoeff
  change (∑ b : Fin 3, ∑ c : Fin 3,
    ((FCP.BFSSSU2.epsilon3 (2 : Fin 3) b c : ℝ) : ℂ) •
      sourcePlane j k s t b c) = _
  exact epsilonTwo_sum (sourcePlane j k s t)

#print axioms orderedWitness_two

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
  simpa only [if_neg hlabel, zero_smul] using
    sourceNormalizedGamma_pairwise_CAR
      (sourceBlockColorLabel (j,s) b) (sourceBlockColorLabel (k,t) c)

#print axioms crossColor_axis_CAR

/-- Reversing both ordered source labels reverses a cross-color plane. -/
theorem sourcePlane_crossColor_reverse (j k : Fin 8) (s t : Fin 2)
    (b c : Fin 3) (hbc : b ≠ c) :
    sourcePlane j k s t b c = -sourcePlane k j t s c b := by
  have h : sourceAxis j s b * sourceAxis k t c =
      -(sourceAxis k t c * sourceAxis j s b) :=
    (add_eq_zero_iff_eq_neg).mp (crossColor_axis_CAR j k s t b c hbc)
  unfold sourcePlane originalPlaneWitness
  change Complex.I • (sourceAxis j s b * sourceAxis k t c) =
    -(Complex.I • (sourceAxis k t c * sourceAxis j s b))
  rw [h, smul_neg]

#print axioms sourcePlane_crossColor_reverse

/-- Normalize the symmetrized difference using only vector algebra. -/
theorem symmetricQuarter (A B : Op) :
    (1 / 4 : ℂ) • ((A - (-B)) + (B - (-A))) =
      (1 / 2 : ℂ) • (A + B) := by
  calc
    _ = (1 / 4 : ℂ) • ((A+B)+(A+B)) := by
      simp only [sub_neg_eq_add, add_comm B A]
    _ = (1 / 2 : ℂ) • (A+B) := by
      rw [← two_smul ℂ (A+B), smul_smul]
      norm_num

#print axioms symmetricQuarter

/-- Exact color-two slice of the previously qualified symmetric witness.
No occupation or complex polarization assertion in this gate. -/
theorem signedWitness_two (j k : Fin 8) (s t : Fin 2) :
    sourceSignedWitness j k s t (2 : Fin 3) =
      (1 / 2 : ℂ) •
        (sourcePlane j k s t (0 : Fin 3) (1 : Fin 3) +
          sourcePlane k j t s (0 : Fin 3) (1 : Fin 3)) := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  unfold sourceSignedWitness
  rw [orderedWitness_two, orderedWitness_two]
  rw [sourcePlane_crossColor_reverse j k s t (1 : Fin 3) (0 : Fin 3) h10,
    sourcePlane_crossColor_reverse k j t s (1 : Fin 3) (0 : Fin 3) h10]
  exact symmetricQuarter _ _

#print axioms signedWitness_two

end
end FCP.BFSSHPCARTL0C1
