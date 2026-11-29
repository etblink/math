import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18BComplexStarCommutant
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG17TauMoment

/-! G18C: literal original axis-moment matrices and their quadratic evaluation.
The half-turn commutations and quarter-turn similarity relations are premises,
not claims of actual flow covariance. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18C
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18B
open MeasureTheory
open scoped BigOperators

def axisSquare (k : SpaceIndex) (X : Boson 2) : ℝ :=
  ∑ A : ColorIndex 2, (X (k, A)) ^ 2

def momentColumn (η : SpinIndex → Boson 2 → Fermion 2)
    (v : SpinIndex → ℂ) (X : Boson 2) : Fermion 2 :=
  ∑ a : SpinIndex, v a • η a X

def momentEntry (w : Boson 2 → ℝ) (η : SpinIndex → Boson 2 → Fermion 2)
    (k : SpaceIndex) (a b : SpinIndex) (X : Boson 2) : ℂ :=
  (↑(w X * axisSquare k X) : ℂ) * inner ℂ (η a X) (η b X)

def momentMatrix (w : Boson 2 → ℝ) (η : SpinIndex → Boson 2 → Fermion 2)
    (k : SpaceIndex) : CMat :=
  fun a b => ∫ X, momentEntry w η k a b X

/-- The matrix represents the actual weighted integral for every spin vector. -/
theorem momentMatrix_eval (w : Boson 2 → ℝ)
    (η : SpinIndex → Boson 2 → Fermion 2) (k : SpaceIndex)
    (v : SpinIndex → ℂ)
    (hi : ∀ a b : SpinIndex, Integrable (momentEntry w η k a b)) :
    (↑(∫ X, w X * axisSquare k X * ‖momentColumn η v X‖ ^ 2) : ℂ) =
      ∑ a : SpinIndex, ∑ b : SpinIndex,
        (star (v a) * v b) * momentMatrix w η k a b := by
  have hp (X : Boson 2) :
      (↑(w X * axisSquare k X * ‖momentColumn η v X‖ ^ 2) : ℂ) =
        ∑ a : SpinIndex, ∑ b : SpinIndex,
          (star (v a) * v b) * momentEntry w η k a b X := by
    have hn :
        (↑(‖momentColumn η v X‖ ^ 2) : ℂ) =
          inner ℂ (momentColumn η v X) (momentColumn η v X) := by
      calc
        (↑(‖momentColumn η v X‖ ^ 2) : ℂ) = (↑‖momentColumn η v X‖ : ℂ) ^ 2 :=
          Complex.ofReal_pow _ _
        _ = _ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (momentColumn η v X)).symm
    rw [Complex.ofReal_mul, hn]
    simp only [momentColumn, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum, momentEntry]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [starRingEnd_apply]
    ring
  rw [← integral_complex_ofReal]
  simp_rw [hp]
  have hb (a b : SpinIndex) :
      Integrable (fun X => (star (v a) * v b) * momentEntry w η k a b X) :=
    (hi a b).const_mul _
  have ha (a : SpinIndex) :
      Integrable (fun X => ∑ b : SpinIndex,
        (star (v a) * v b) * momentEntry w η k a b X) :=
    integrable_finsetSum Finset.univ (fun b _ => hb a b)
  rw [integral_finsetSum Finset.univ (fun a _ => ha a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum Finset.univ (fun b _ => hb a b)]
  apply Finset.sum_congr rfl
  intro b _
  exact integral_const_mul _ _

/-- Only the ninth compression needs the scalar-commutant theorem. -/
theorem momentMatrix_eq_ninth (M : AlgebraData 2)
    (w : Boson 2 → ℝ) (η : SpinIndex → Boson 2 → Fermion 2)
    (S V : SpaceIndex → CMat)
    (hc : ∀ i : SpaceIndex,
      momentMatrix w η 8 * (M.gamma i * M.gamma 8).map Complex.ofReal =
        (M.gamma i * M.gamma 8).map Complex.ofReal * momentMatrix w η 8)
    (hu : ∀ k : SpaceIndex, S k * V k = 1)
    (he : ∀ k : SpaceIndex,
      momentMatrix w η k = S k * momentMatrix w η 8 * V k)
    (k : SpaceIndex) :
    momentMatrix w η k = momentMatrix w η 8 := by
  obtain ⟨z, hz⟩ := complex_star_commutant_scalar M.gamma M.gamma_clifford
    (momentMatrix w η 8) hc
  calc
    momentMatrix w η k = S k * momentMatrix w η 8 * V k := he k
    _ = momentMatrix w η 8 := by
      rw [hz, mul_smul_comm, mul_one, smul_mul_assoc, hu k]

/-- The literal ninth-axis share follows for an arbitrary spin vector. -/
theorem ninth_moment_of_compression (M : AlgebraData 2)
    (w : Boson 2 → ℝ) (η : SpinIndex → Boson 2 → Fermion 2)
    (S V : SpaceIndex → CMat) (v : SpinIndex → ℂ)
    (hi : ∀ k : SpaceIndex, ∀ a b : SpinIndex, Integrable (momentEntry w η k a b))
    (hd : ∀ k : SpaceIndex,
      Integrable (fun X => w X * axisSquare k X * ‖momentColumn η v X‖ ^ 2))
    (hc : ∀ i : SpaceIndex,
      momentMatrix w η 8 * (M.gamma i * M.gamma 8).map Complex.ofReal =
        (M.gamma i * M.gamma 8).map Complex.ofReal * momentMatrix w η 8)
    (hu : ∀ k : SpaceIndex, S k * V k = 1)
    (he : ∀ k : SpaceIndex,
      momentMatrix w η k = S k * momentMatrix w η 8 * V k) :
    (∫ X, w X * axisSquare 8 X * ‖momentColumn η v X‖ ^ 2) =
      (∫ X, w X * ‖X‖ ^ 2 * ‖momentColumn η v X‖ ^ 2) / 9 := by
  have heq (k : SpaceIndex) :
      (∫ X, w X * axisSquare k X * ‖momentColumn η v X‖ ^ 2) =
        ∫ X, w X * axisSquare 8 X * ‖momentColumn η v X‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [momentMatrix_eval w η k v (hi k), momentMatrix_eval w η 8 v (hi 8),
      momentMatrix_eq_ninth M w η S V hc hu he k]
  have hnorm (X : Boson 2) : ‖X‖ ^ 2 = ∑ k : SpaceIndex, axisSquare k X := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp only [axisSquare, Real.norm_eq_abs, sq_abs]
  have hp (X : Boson 2) :
      w X * ‖X‖ ^ 2 * ‖momentColumn η v X‖ ^ 2 =
        ∑ k : SpaceIndex, w X * axisSquare k X * ‖momentColumn η v X‖ ^ 2 := by
    rw [hnorm, Finset.mul_sum, Finset.sum_mul]
  have hsum :
      (∫ X, w X * ‖X‖ ^ 2 * ‖momentColumn η v X‖ ^ 2) =
        9 * ∫ X, w X * axisSquare 8 X * ‖momentColumn η v X‖ ^ 2 := by
    simp_rw [hp]
    rw [integral_finsetSum Finset.univ (fun k _ => hd k)]
    simp_rw [heq]
    simp [SpaceIndex, nsmul_eq_mul]
  linarith

#print axioms momentMatrix_eval
#print axioms momentMatrix_eq_ninth
#print axioms ninth_moment_of_compression
end
end FCP.BFSSP3AuxHardyG18C
