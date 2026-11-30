import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HAGenericExponential

/-! Conditional test of the finite exponential on the original Fock carrier. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD0
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSP3AuxHardyG18G
open FCP.BFSSSource48NormalizedFockGamma
open scoped BigOperators

private theorem euclidean_complete (n : ℕ) :
    CompleteSpace (EuclideanSpace ℂ (Fin n)) :=
  PiLp.completeSpace 2 (fun _ : Fin n => ℂ)

set_option maxRecDepth 4096 in
set_option diagnostics true in
/-- Check the native carrier while the operators and coefficient matrix are abstract. -/
theorem native_exponential_intertwine (K : Op) (g : Source48Label → Op)
    (C : Matrix Source48Label Source48Label ℂ)
    (h : ∀ q, K * g q - g q * K = ∑ p : Source48Label, C p q • g p)
    (q : Source48Label) :
    NormedSpace.exp K * g q =
      (∑ p : Source48Label, (NormedSpace.exp C) p q • g p) * NormedSpace.exp K := by
  let : CompleteSpace (Fermion 2) := euclidean_complete (2 ^ (8 * colorDim 2))
  exact FCP.BFSSP3AuxHardyG18HA.finite_exponential_intertwine_op
    (H := Fermion 2) (ι := Source48Label) K g C h q

attribute [local irreducible] sourceNormalizedGamma planeK

set_option maxRecDepth 4096 in
set_option diagnostics true in
/-- Bind the actual plane unitary while taking the scaled column identity as a premise. -/
theorem plane_intertwine_of_scaled_commutator (M : AlgebraData 2) (i : SpaceIndex)
    (t : ℝ) (C : Matrix Source48Label Source48Label ℂ)
    (h : ∀ q : Source48Label,
      ((t : ℂ) • planeK M i) * sourceNormalizedGamma q -
        sourceNormalizedGamma q * ((t : ℂ) • planeK M i) =
        ∑ p : Source48Label, C p q • sourceNormalizedGamma p)
    (q : Source48Label) :
    (planeUnitary M i t : Op) * sourceNormalizedGamma q =
      (∑ p : Source48Label, (NormedSpace.exp C) p q • sourceNormalizedGamma p) *
        (planeUnitary M i t : Op) := by
  change NormedSpace.exp ((t : ℂ) • planeK M i) * sourceNormalizedGamma q =
    (∑ p : Source48Label, (NormedSpace.exp C) p q • sourceNormalizedGamma p) *
      NormedSpace.exp ((t : ℂ) • planeK M i)
  exact native_exponential_intertwine ((t : ℂ) • planeK M i)
    sourceNormalizedGamma C h q

#print axioms native_exponential_intertwine
#print axioms plane_intertwine_of_scaled_commutator
end
end FCP.BFSSP3AuxHardyG18HBD0
