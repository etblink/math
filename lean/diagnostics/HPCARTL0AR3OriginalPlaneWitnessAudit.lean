import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0AR3OriginalPlaneWitness

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

namespace FCP.BFSSHPCARTL0AR3Independent
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V0
open FCP.BFSSS1V5
open FCP.BFSSSource48QuadraticUnitAxes
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSHPCARTL0AR3

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

private theorem literal_color_pair_sum :
    source48Quadratic
      (sourceBlockColorAxis (0, 0) 0 + sourceBlockColorAxis (0, 0) 1) = 2 := by
  classical
  let a : Source48Vector := sourceBlockColorAxis (0, 0) 0
  let b : Source48Vector := sourceBlockColorAxis (0, 0) 1
  have ha : source48Quadratic a = 1 := sourceBlockColorAxis_quadratic_one 0 0 0
  have hb : source48Quadratic b = 1 := sourceBlockColorAxis_quadratic_one 0 0 1
  have hne : sourceBlockColorLabel (0, 0) 0 ≠ sourceBlockColorLabel (0, 0) 1 := by
    intro h
    have hp : (((0, 0) : RealSpinBlock), (0 : ColorLabel)) =
        (((0, 0) : RealSpinBlock), (1 : ColorLabel)) :=
      sourceBlockColorLabel_injective h
    have hc := congrArg Prod.snd hp
    norm_num at hc
  change source48Quadratic (a + b) = 2
  rw [source48Quadratic_eq_dot]
  change (∑ p : Source48Label, (a p + b p) * (a p + b p)) = 2
  calc
    (∑ p : Source48Label, (a p + b p) * (a p + b p)) =
        ∑ p : Source48Label, (a p * a p + b p * b p) := by
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : p = sourceBlockColorLabel (0, 0) 0
      · subst p
        simp [a, b, sourceBlockColorAxis, hne, Ne.symm hne]
      · have hz : a p = 0 := by
          simp [a, sourceBlockColorAxis, h, Ne.symm h]
        simp [hz]
    _ = 2 := by
      rw [Finset.sum_add_distrib]
      change Matrix.dotProduct a a + Matrix.dotProduct b b = 2
      rw [← source48Quadratic_eq_dot, ← source48Quadratic_eq_dot, ha, hb]
      norm_num

/-- A literal normalized original spin-block pair, not a free CAR model. -/
theorem literal_color_plane_involution :
    let W := originalPlaneWitness
      (sourceBlockColorAxis (0, 0) 0) (sourceBlockColorAxis (0, 0) 1)
    W = Complex.I •
      (sourceNormalizedGamma (sourceBlockColorLabel (0, 0) 0) *
        sourceNormalizedGamma (sourceBlockColorLabel (0, 0) 1)) ∧
      star W = W ∧ W * W = (1 : Op) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [originalPlaneWitness, sourceGammaRealLinear_axis, sourceGammaRealLinear_axis]
  · exact originalPlaneWitness_selfAdjoint _ _
      (sourceBlockColorAxis_quadratic_one 0 0 0)
      (sourceBlockColorAxis_quadratic_one 0 0 1) literal_color_pair_sum
  · exact originalPlaneWitness_sq_one _ _
      (sourceBlockColorAxis_quadratic_one 0 0 0)
      (sourceBlockColorAxis_quadratic_one 0 0 1) literal_color_pair_sum

/-- A single-vector sign reversal flips the plane witness. This is
the finite algebra sign test, not the construction of a Weyl representative. -/
theorem original_plane_sign_reverse (v w : Source48Vector) :
    originalPlaneWitness v (-w) = -originalPlaneWitness v w := by
  simp [originalPlaneWitness]

#print axioms literal_color_plane_involution
#print axioms original_plane_sign_reverse

end
end FCP.BFSSHPCARTL0AR3Independent
