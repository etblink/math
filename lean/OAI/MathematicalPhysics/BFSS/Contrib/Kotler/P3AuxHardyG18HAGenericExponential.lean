import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18GFermionRotation
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! G18HA: isolated generic proof. Lift a finite family commutator identity to exponential
intertwining using a square matrix with identical rows. The auxiliary
matrix is only a proof device; its entries are original operators.
No group construction, differential equations, or new Fock carrier. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HA
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSP3AuxHardyG18G
open FCP.BFSSSource48NormalizedFockGamma
open scoped BigOperators

section Generic
open scoped Matrix.Norms.Operator
variable {ι A : Type*} [Fintype ι]
  [NormedRing A] [NormedAlgebra ℂ A]

private theorem scalar_right (c : ℂ) (x : A) :
    x * algebraMap ℂ A c = c • x :=
  (Algebra.commutes c x).symm.trans (Algebra.smul_def c x).symm

theorem scale_commutator (K : A) (g : ι → A) (c : ι → ℂ)
    (t : ℂ) (q : ι)
    (h : K * g q - g q * K = ∑ p : ι, c p • g p) :
    (t • K) * g q - g q * (t • K) =
      ∑ p : ι, (t * c p) • g p := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h, Finset.smul_sum]
  simp only [smul_smul]

variable [DecidableEq ι] [CompleteSpace A]

set_option backward.isDefEq.respectTransparency false in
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
  let hcomplete : CompleteSpace (Matrix ι ι A) :=
    inferInstanceAs (CompleteSpace (ι → ι → A))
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
  have hD : NormedSpace.exp D = Matrix.diagonal (fun _ : ι => NormedSpace.exp K) := by
    change NormedSpace.exp (Matrix.diagonal (fun _ : ι => K)) = _
    rw [Matrix.exp_diagonal, Pi.exp_def]
  have he : G * NormedSpace.exp (C' + D) = NormedSpace.exp D * G :=
    @SemiconjBy.exp_right (Matrix ι ι A) _ _ hcomplete G (C' + D) D hs
  rw [Matrix.exp_add_of_commute _ _ hc, ← mul_assoc, hmap, hD] at he
  have hq := congrArg (fun T : Matrix ι ι A => T q q) he
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply] at hq
  change (∑ p : ι, g p * algebraMap ℂ A ((NormedSpace.exp C) p q)) *
      NormedSpace.exp K = NormedSpace.exp K * g q at hq
  simp only [scalar_right] at hq
  exact hq.symm
end Generic

-- Resolve native CLM structures at an abstract Hilbert carrier instead
-- of installing a second set of ring/algebra instances on Fermion 2.
theorem scale_commutator_op {H ι : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [Fintype ι]
    (K : H →L[ℂ] H) (g : ι → (H →L[ℂ] H)) (c : ι → ℂ)
    (t : ℂ) (q : ι)
    (h : K * g q - g q * K = ∑ p : ι, c p • g p) :
    (t • K) * g q - g q * (t • K) =
      ∑ p : ι, (t * c p) • g p :=
  scale_commutator K g c t q h

theorem finite_exponential_intertwine_op {H ι : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [Fintype ι] [DecidableEq ι]
    (K : H →L[ℂ] H) (g : ι → (H →L[ℂ] H))
    (C : Matrix ι ι ℂ)
    (h : ∀ q, K * g q - g q * K = ∑ p : ι, C p q • g p)
    (q : ι) :
    NormedSpace.exp K * g q =
      (∑ p : ι, (NormedSpace.exp C) p q • g p) * NormedSpace.exp K := by
  let : CompleteSpace (H →L[ℂ] H) := ContinuousLinearMap.instCompleteSpace
  exact finite_exponential_intertwine K g C h q

#print axioms scale_commutator
#print axioms finite_exponential_intertwine
#print axioms scale_commutator_op
#print axioms finite_exponential_intertwine_op
end
end FCP.BFSSP3AuxHardyG18HA
