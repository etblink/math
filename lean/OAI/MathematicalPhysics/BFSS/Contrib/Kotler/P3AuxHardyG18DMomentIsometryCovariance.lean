import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18CWeightedMomentCompression

/-! G18D: change of variables on the original configuration and fermion
carriers. The pointwise column intertwining is a premise, not a construction
of the actual compact-flow operators. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18D
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18B FCP.BFSSP3AuxHardyG18C
open MeasureTheory
open scoped BigOperators

/-- A real spatial isometry preserves volume; the fiber isometry preserves
inner products. Only literal column intertwining and the two scalar
transformation identities are needed to obtain compression covariance. -/
theorem momentMatrix_covariance (w : Boson 2 → ℝ)
    (η : SpinIndex → Boson 2 → Fermion 2) (k l : SpaceIndex)
    (R : Boson 2 ≃ₗᵢ[ℝ] Boson 2) (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2)
    (S : CMat)
    (hi : ∀ i j : SpinIndex, Integrable (momentEntry w η k i j))
    (hw : ∀ X, w (R X) = w X)
    (hm : ∀ X, axisSquare l (R X) = axisSquare k X)
    (hη : ∀ a X, U (η a (R X)) = momentColumn η (fun i => S i a) X) :
    momentMatrix w η l = S.conjTranspose * (momentMatrix w η k * S) := by
  apply Matrix.ext
  intro a b
  have hp (X : Boson 2) : momentEntry w η l a b (R X) =
      ∑ i : SpinIndex, ∑ j : SpinIndex,
        (star (S i a) * S j b) * momentEntry w η k i j X := by
    have hinner : inner ℂ (η a (R X)) (η b (R X)) =
        inner ℂ (momentColumn η (fun i => S i a) X)
          (momentColumn η (fun j => S j b) X) := calc
      _ = inner ℂ (U (η a (R X))) (U (η b (R X))) :=
        (U.inner_map_map _ _).symm
      _ = _ := by rw [hη a X, hη b X]
    change (↑(w (R X) * axisSquare l (R X)) : ℂ) *
      inner ℂ (η a (R X)) (η b (R X)) = _
    rw [hw X, hm X, hinner]
    simp only [momentColumn, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum, momentEntry]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [starRingEnd_apply]
    ring
  change (∫ X, momentEntry w η l a b X) =
    (S.conjTranspose * (momentMatrix w η k * S)) a b
  have hchange : (∫ X, momentEntry w η l a b (R X)) =
      ∫ X, momentEntry w η l a b X :=
    R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding _
  rw [← hchange]
  simp_rw [hp]
  have hb (i j : SpinIndex) :
      Integrable (fun X => (star (S i a) * S j b) * momentEntry w η k i j X) :=
    (hi i j).const_mul _
  have ha (i : SpinIndex) :
      Integrable (fun X => ∑ j : SpinIndex,
        (star (S i a) * S j b) * momentEntry w η k i j X) :=
    integrable_finsetSum Finset.univ (fun j _ => hb i j)
  rw [integral_finsetSum Finset.univ (fun i _ => ha i)]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ => hb i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  change (star (S i a) * S j b) * momentMatrix w η k i j =
    star (S i a) * (momentMatrix w η k i j * S j b)
  ring

/-- Invariance under a unitary spin conjugation gives commutation. -/
theorem commutes_of_conjugation (A S : CMat)
    (h : A = S.conjTranspose * (A * S))
    (hu : S * S.conjTranspose = 1) : A * S = S * A := by
  calc
    A * S = S * (S.conjTranspose * (A * S)) := by rw [← mul_assoc, hu, one_mul]
    _ = S * A := by rw [← h]

#print axioms momentMatrix_covariance
#print axioms commutes_of_conjugation
end
end FCP.BFSSP3AuxHardyG18D
