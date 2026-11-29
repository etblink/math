import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HAGenericExponential

/-! G18HB: instantiate the qualified G18HA CLM theorems at symbolic
Euclidean dimension before binding the literal original Fock operators.
No new operator instances and no change to the generic proof. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HB
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSP3AuxHardyG18G
open FCP.BFSSSource48NormalizedFockGamma
open scoped BigOperators

abbrev EuclideanOp (n : ℕ) :=
  EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)

/-- Fix the actual source label type while the carrier dimension remains
symbolic. No local replacement ring or algebra instances. -/
theorem euclidean_scale (n : ℕ) (K : EuclideanOp n)
    (g : Source48Label → EuclideanOp n) (c : Source48Label → ℂ)
    (t : ℂ) (q : Source48Label)
    (h : K * g q - g q * K = ∑ p : Source48Label, c p • g p) :
    (t • K) * g q - g q * (t • K) =
      ∑ p : Source48Label, (t * c p) • g p :=
  FCP.BFSSP3AuxHardyG18HA.scale_commutator_op
    (H := EuclideanSpace ℂ (Fin n)) (ι := Source48Label) K g c t q h

/-- Convert the native real coefficient action and scale the commutator before
specializing to the original Fock dimension. -/
private theorem euclidean_scale_real_matrix (n : ℕ) (K : EuclideanOp n)
    (g : Source48Label → EuclideanOp n) (C : Matrix Source48Label Source48Label ℝ)
    (t : ℝ) (q : Source48Label)
    (h : K * g q - g q * K = ∑ p : Source48Label, C p q • g p) :
    ((t : ℂ) • K) * g q - g q * ((t : ℂ) • K) =
      ∑ p : Source48Label, ((t : ℂ) • C.map Complex.ofReal) p q • g p := by
  have hComplex : K * g q - g q * K =
      ∑ p : Source48Label, (C p q : ℂ) • g p := by
    refine h.trans ?_
    apply Finset.sum_congr rfl
    intro p _
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro a
    change (C p q : ℝ) • (g p v) a = (C p q : ℂ) • (g p v) a
    exact (Complex.coe_smul (C p q) ((g p v) a)).symm
  change ((t : ℂ) • K) * g q - g q * ((t : ℂ) • K) =
    ∑ p : Source48Label, ((t : ℂ) * (C p q : ℂ)) • g p
  exact euclidean_scale n K g (fun p => (C p q : ℂ)) (t : ℂ) q hComplex

/-- As in G18G R3, invoke native PiLp completeness at symbolic dimension.
The G18HA operator adapter supplies native CLM completeness. -/
theorem euclidean_intertwine (n : ℕ) (K : EuclideanOp n)
    (g : Source48Label → EuclideanOp n)
    (C : Matrix Source48Label Source48Label ℂ)
    (h : ∀ q, K * g q - g q * K = ∑ p : Source48Label, C p q • g p)
    (q : Source48Label) :
    NormedSpace.exp K * g q =
      (∑ p : Source48Label, (NormedSpace.exp C) p q • g p) * NormedSpace.exp K := by
  let : CompleteSpace (EuclideanSpace ℂ (Fin n)) :=
    PiLp.completeSpace 2 (fun _ : Fin n => ℂ)
  exact FCP.BFSSP3AuxHardyG18HA.finite_exponential_intertwine_op
    (H := EuclideanSpace ℂ (Fin n)) (ι := Source48Label) K g C h q

/-- Preserve the original complex scalar embedding and source label order. -/
def planeCoefficients (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) :
    Matrix Source48Label Source48Label ℂ :=
  (t : ℂ) • (planeMatrix M i).map Complex.ofReal

-- R3 diagnostics show deep unfolding of the source Majorana exterior
-- algebra construction. Keep these existing definitions opaque to the
-- elaborator locally; the kernel and their qualified identities are unchanged.
attribute [local irreducible] sourceNormalizedGamma planeK

set_option maxRecDepth 4096 in
set_option diagnostics true in
theorem scaled_plane_commutator (M : AlgebraData 2) (i : SpaceIndex)
    (t : ℝ) (q : Source48Label) :
    ((t : ℂ) • planeK M i) * sourceNormalizedGamma q -
      sourceNormalizedGamma q * ((t : ℂ) • planeK M i) =
      ∑ p : Source48Label, planeCoefficients M i t p q • sourceNormalizedGamma p :=
  euclidean_scale_real_matrix (2 ^ (8 * colorDim 2)) (planeK M i)
    sourceNormalizedGamma (planeMatrix M i) t q (planeK_commutator M i q)

set_option maxRecDepth 4096 in
set_option diagnostics true in
/-- Finite Majorana covariance on the literal original unitary. -/
theorem planeMajorana_intertwine (M : AlgebraData 2) (i : SpaceIndex)
    (t : ℝ) (q : Source48Label) :
    (planeUnitary M i t : Op) * sourceNormalizedGamma q =
      (∑ p : Source48Label, (NormedSpace.exp (planeCoefficients M i t)) p q •
        sourceNormalizedGamma p) * (planeUnitary M i t : Op) := by
  let K : Op := (t : ℂ) • planeK M i
  let C : Matrix Source48Label Source48Label ℂ := planeCoefficients M i t
  have h : ∀ b : Source48Label, K * sourceNormalizedGamma b -
      sourceNormalizedGamma b * K =
        ∑ p : Source48Label, C p b • sourceNormalizedGamma p := by
    intro b
    exact scaled_plane_commutator M i t b
  change NormedSpace.exp K * sourceNormalizedGamma q =
    (∑ p : Source48Label, (NormedSpace.exp C) p q • sourceNormalizedGamma p) *
      NormedSpace.exp K
  exact euclidean_intertwine (2 ^ (8 * colorDim 2))
    K sourceNormalizedGamma C h q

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

#print axioms euclidean_scale
#print axioms euclidean_intertwine
#print axioms scaled_plane_commutator
#print axioms planeMajorana_intertwine
#print axioms planeMajorana_conjugation
end
end FCP.BFSSP3AuxHardyG18HB
