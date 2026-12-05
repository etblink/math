import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B2AR2OriginalSignedColorCovariance

/-!
ART-L0B2B: contract the qualified signed triple with the original
orthogonal color coefficients. Rows are output colors, columns input.
Scalar finite-dimensional algebra only; no Fock sums in this gate.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0B2B
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSHPCARTL0B2AR2
open FCP.BFSSIBIG0B1NativeDetOne

/-- The left inverse for a column-orthogonal matrix, on the literal
three-color scalar carrier. Separate finite-sum normalization. -/
theorem colorColumn_leftInverse
    (R : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ)
    (horth : ∀ a x : Fin 3,
      (∑ A : Fin 3, R A a * R A x) = if a = x then 1 else 0)
    (hw : ∀ A : Fin 3, w A = ∑ x : Fin 3, R A x * v x)
    (a : Fin 3) :
    (∑ A : Fin 3, R A a * w A) = v a := by
  calc
    _ = ∑ A : Fin 3, R A a * (∑ x : Fin 3, R A x * v x) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [hw A]
    _ = ∑ A : Fin 3, ∑ x : Fin 3, (R A a * R A x) * v x := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact (mul_assoc (R A a) (R A x) (v x)).symm
    _ = ∑ x : Fin 3, ∑ A : Fin 3, (R A a * R A x) * v x := by
      rw [Finset.sum_comm]
    _ = ∑ x : Fin 3, (∑ A : Fin 3, R A a * R A x) * v x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
    _ = ∑ x : Fin 3, (if a = x then (1 : ℝ) else 0) * v x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [horth a x]
    _ = v a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa
        simp [Ne.symm hxa]
      · simp

#print axioms colorColumn_leftInverse

/-- Two-input contraction with output colors B,C. The transpose of
the signed triple uses det(R)=1; the column left inverse removes
the third rotation. -/
theorem epsilonPair_of_det_one
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hd : R.det = 1)
    (horth : ∀ a x : Fin 3,
      (∑ A : Fin 3, R A a * R A x) = if a = x then 1 else 0)
    (a B C : Fin 3) :
    (∑ b : Fin 3, ∑ c : Fin 3,
      FCP.BFSSSU2.epsilon3 a b c * R B b * R C c) =
    ∑ A : Fin 3, R A a * FCP.BFSSSU2.epsilon3 A B C := by
  let v : Fin 3 → ℝ := fun x =>
    ∑ b : Fin 3, ∑ c : Fin 3,
      FCP.BFSSSU2.epsilon3 x b c * R B b * R C c
  let w : Fin 3 → ℝ := fun A => FCP.BFSSSU2.epsilon3 A B C
  have hw (A : Fin 3) : w A = ∑ x : Fin 3, R A x * v x := by
    symm
    calc
      _ = ∑ x : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          FCP.BFSSSU2.epsilon3 x b c * R A x * R B b * R C c := by
        simp only [v, Fin.sum_univ_three]
        ring
      _ = w A := by
        simpa only [w, Matrix.transpose_apply, Matrix.det_transpose, hd, one_mul]
          using epsilonTriple_eq_det R.transpose A B C
  change v a = ∑ A : Fin 3, R A a * w A
  exact (colorColumn_leftInverse R v w horth hw a).symm

#print axioms epsilonPair_of_det_one

/-- Original G3A adjoint, not a surrogate SO(3) matrix. -/
theorem originalAdjoint_epsilonPair (g : GaugeGroup 2)
    (a B C : ColorIndex 2) :
    (∑ b : ColorIndex 2, ∑ c : ColorIndex 2,
      FCP.BFSSSU2.epsilon3 a b c *
        FCP.BFSSSU2GaugeG3A.adjointColorMatrix g B b *
        FCP.BFSSSU2GaugeG3A.adjointColorMatrix g C c) =
    ∑ A : ColorIndex 2,
      FCP.BFSSSU2GaugeG3A.adjointColorMatrix g A a *
        FCP.BFSSSU2.epsilon3 A B C := by
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    FCP.BFSSSU2GaugeG3A.adjointColorMatrix g
  have hd : R.det = 1 := originalAdjointColorMatrix_det_one g
  have horth (i j : Fin 3) :
      (∑ A : Fin 3, R A i * R A j) = if i = j then 1 else 0 :=
    FCP.BFSSSU2GaugeG3A.adjointCoefficient_orthogonal g i j
  change (∑ b : Fin 3, ∑ c : Fin 3,
    FCP.BFSSSU2.epsilon3 a b c * R B b * R C c) =
      ∑ A : Fin 3, R A a * FCP.BFSSSU2.epsilon3 A B C
  exact epsilonPair_of_det_one R hd horth a B C

#print axioms originalAdjoint_epsilonPair

end
end FCP.BFSSHPCARTL0B2B
