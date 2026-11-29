import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18GFermionRotation
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! G18H: lift a finite family commutator identity to exponential
intertwining using a square matrix with identical rows. The auxiliary
matrix is only a proof device; its entries are original operators.
No group construction, differential equations, or new Fock carrier. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18H
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSP3AuxHardyG18G
open FCP.BFSSSource48NormalizedFockGamma
open scoped BigOperators Matrix.Norms.Operator

section Generic
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem scalar_right (c : ℂ) (x : A) :
    x * algebraMap ℂ A c = c • x :=
  (Algebra.commutes c x).symm.trans (Algebra.smul_def c x).symm

/-- If ad(K) acts on a finite family g by the columns of C, then
exp(K) g_q = (sum_p exp(C)_{pq} g_p) exp(K).
All noncommutative multiplication order is retained. -/
theorem finite_exponential_intertwine (K : A) (g : ι → A)
    (C : Matrix ι ι ℂ)
    (h : ∀ q, K * g q - g q * K = ∑ p : ι, C p q • g p)
    (q : ι) :
    NormedSpace.exp K * g q =
      (∑ p : ι, (NormedSpace.exp C) p q • g p) * NormedSpace.exp K := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let D : Matrix ι ι A := Matrix.diagonal (fun _ => K)
  let G : Matrix ι ι A := Matrix.of (fun _ b => g b)
  let f : Matrix ι ι ℂ →+* Matrix ι ι A := (algebraMap ℂ A).mapMatrix
  let C' : Matrix ι ι A := f C
  have hc : Commute C' D := by
    change C' * D = D * C'
    apply Matrix.ext
    intro a b
    change (C' * Matrix.diagonal (fun _ : ι => K)) a b =
      (Matrix.diagonal (fun _ : ι => K) * C') a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact Algebra.commutes (C a b) K
  have hs : SemiconjBy G (C' + D) D := by
    change G * (C' + D) = D * G
    apply Matrix.ext
    intro a b
    rw [mul_add, Matrix.add_apply]
    change (G * C') a b + (G * Matrix.diagonal (fun _ : ι => K)) a b =
      (Matrix.diagonal (fun _ : ι => K) * G) a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
    change (∑ p : ι, g p * algebraMap ℂ A (C p b)) + g b * K = K * g b
    simp only [scalar_right, ← h b, sub_add_cancel]
  have hf : Continuous f := by
    change Continuous (fun T : Matrix ι ι ℂ => T.map (algebraMap ℂ A))
    exact continuous_id.matrix_map (continuous_algebraMap ℂ A)
  have hmap : NormedSpace.exp C' = f (NormedSpace.exp C) :=
    (NormedSpace.map_exp f hf C).symm
  have hD : NormedSpace.exp D = Matrix.diagonal (fun _ : ι => NormedSpace.exp K) :=
    Matrix.exp_diagonal _
  have he : G * NormedSpace.exp (C' + D) = NormedSpace.exp D * G :=
    hs.exp_right
  rw [Matrix.exp_add_of_commute _ _ hc, ← mul_assoc, hmap, hD] at he
  have hq := congrArg (fun T : Matrix ι ι A => T q q) he
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply] at hq
  change (∑ p : ι, g p * algebraMap ℂ A ((NormedSpace.exp C) p q)) *
      NormedSpace.exp K = NormedSpace.exp K * g q at hq
  simp only [scalar_right] at hq
  exact hq.symm
end Generic

/-- Preserve the original complex scalar embedding and source label order. -/
def planeCoefficients (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) :
    Matrix Source48Label Source48Label ℂ :=
  (t : ℂ) • (planeMatrix M i).map Complex.ofReal

private theorem scaled_plane_commutator (M : AlgebraData 2) (i : SpaceIndex)
    (t : ℝ) (q : Source48Label) :
    ((t : ℂ) • planeK M i) * sourceNormalizedGamma q -
      sourceNormalizedGamma q * ((t : ℂ) • planeK M i) =
      ∑ p : Source48Label, planeCoefficients M i t p q • sourceNormalizedGamma p := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, planeK_commutator, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [FCP.BFSSS1V52L9E5B0.originalFockOperator_real_smul_eq_complex_smul, smul_smul]
  rfl

-- Same explicit native completeness route as qualified G18G R3.
private theorem completeOp (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] :
    CompleteSpace (H →L[ℂ] H) :=
  ContinuousLinearMap.instCompleteSpace

private theorem euclideanOp_complete (n : ℕ) :
    CompleteSpace (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  let : CompleteSpace (EuclideanSpace ℂ (Fin n)) :=
    PiLp.completeSpace 2 (fun _ : Fin n => ℂ)
  exact completeOp (EuclideanSpace ℂ (Fin n))

/-- Finite Majorana covariance on the literal original unitary. -/
theorem planeMajorana_intertwine (M : AlgebraData 2) (i : SpaceIndex)
    (t : ℝ) (q : Source48Label) :
    (planeUnitary M i t : Op) * sourceNormalizedGamma q =
      (∑ p : Source48Label, (NormedSpace.exp (planeCoefficients M i t)) p q •
        sourceNormalizedGamma p) * (planeUnitary M i t : Op) := by
  let : CompleteSpace Op := euclideanOp_complete (2 ^ (8 * colorDim 2))
  exact finite_exponential_intertwine ((t : ℂ) • planeK M i)
    sourceNormalizedGamma (planeCoefficients M i t) (scaled_plane_commutator M i t) q

theorem planeMajorana_conjugation (M : AlgebraData 2) (i : SpaceIndex)
    (t : ℝ) (q : Source48Label) :
    (planeUnitary M i t : Op) * sourceNormalizedGamma q *
      star (planeUnitary M i t : Op) =
      ∑ p : Source48Label, (NormedSpace.exp (planeCoefficients M i t)) p q •
        sourceNormalizedGamma p := by
  rw [planeMajorana_intertwine, mul_assoc]
  have h : (planeUnitary M i t : Op) * star (planeUnitary M i t : Op) = 1 :=
    Unitary.mul_star_self_of_mem (planeUnitary M i t).property
  rw [h, mul_one]

#print axioms finite_exponential_intertwine
#print axioms planeMajorana_intertwine
#print axioms planeMajorana_conjugation
end
end FCP.BFSSP3AuxHardyG18H
