import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52LiteralFirstJet
import OAI.MathematicalPhysics.BFSS.Core

/-! Literal invariant factors and the three ordered polynomial core families of the fixed trial. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum
open scoped BigOperators

abbrev TrialColor := Fin 3
abbrev TrialCoordinates := SpaceIndex → TrialColor → ℝ

def trialCoordinates (X : Boson 2) : TrialCoordinates := fun i a => X (i, a)

theorem trialCoordinates_smul (t : ℝ) (X : Boson 2) :
    trialCoordinates (t • X) = t • trialCoordinates X := rfl

def invariantS (x : TrialCoordinates) : ℝ := ∑ i : SpaceIndex, ∑ a : TrialColor, x i a ^ 2

private def gram (x : TrialCoordinates) (a b : TrialColor) : ℝ :=
  ∑ i : SpaceIndex, x i a * x i b

def invariantU (x : TrialCoordinates) : ℝ :=
  ∑ a : TrialColor, ∑ b ∈ Finset.Ioi a, (gram x a a * gram x b b - gram x a b ^ 2)

theorem invariantS_smul (t : ℝ) (x : TrialCoordinates) : invariantS (t • x) = t ^ 2 * invariantS x := by
  simp only [invariantS, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem gram_smul (t : ℝ) (x : TrialCoordinates) (a b : TrialColor) :
    gram (t • x) a b = t ^ 2 * gram x a b := by
  simp only [gram, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem invariantU_smul (t : ℝ) (x : TrialCoordinates) : invariantU (t • x) = t ^ 4 * invariantU x := by
  simp only [invariantU, gram_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

#print axioms invariantS_smul
#print axioms invariantU_smul

private abbrev Tensor (I J : Type*) := I → I → I → J × J × J → ℝ

private def delta {I : Type*} [DecidableEq I] (a b : I) : ℝ := if a = b then 1 else 0

private def traceInsertion {I J : Type*} [Fintype I] [DecidableEq I] (T : Tensor I J) : Tensor I J :=
  fun a b c p => delta a b * (∑ d : I, T d d c p) +
    delta a c * (∑ d : I, T d d b p) + delta b c * (∑ d : I, T d d a p)

private theorem traceInsertion_smul {I J : Type*} [Fintype I] [DecidableEq I]
    (t : ℝ) (T : Tensor I J) : traceInsertion (t • T) = t • traceInsertion T := by
  funext a b c p
  simp only [traceInsertion, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private def swapTensor {I J : Type*} (T : Tensor I J) : Tensor J I :=
  fun i j k p => T p.1 p.2.1 p.2.2 (i, j, k)

private theorem swapTensor_smul {I J : Type*} (t : ℝ) (T : Tensor I J) :
    swapTensor (t • T) = t • swapTensor T := rfl

/-- Sum the six color-slot permutations of the coordinate cube. -/
private def colorSymmetricCube (x : TrialCoordinates) : Tensor TrialColor SpaceIndex :=
  fun a b c p =>
    let i := p.1
    let j := p.2.1
    let k := p.2.2
    x i a * x j b * x k c + x i a * x j c * x k b +
      x i b * x j a * x k c + x i b * x j c * x k a +
      x i c * x j a * x k b + x i c * x j b * x k a

private theorem colorSymmetricCube_smul (t : ℝ) (x : TrialCoordinates) :
    colorSymmetricCube (t • x) = t ^ 3 • colorSymmetricCube x := by
  funext a b c p
  simp only [colorSymmetricCube, Pi.smul_apply, smul_eq_mul]
  ring

/-- First remove the color trace, then insert the spatial trace, in the frozen ordered tensor. -/
def orderedH3Tensor (x : TrialCoordinates) : Tensor TrialColor SpaceIndex :=
  let U := colorSymmetricCube x
  swapTensor (traceInsertion (swapTensor ((5 : ℝ) • U - traceInsertion U)))

theorem orderedH3Tensor_smul (t : ℝ) (x : TrialCoordinates) :
    orderedH3Tensor (t • x) = t ^ 3 • orderedH3Tensor x := by
  simp only [orderedH3Tensor, colorSymmetricCube_smul, traceInsertion_smul, ← smul_sub,
    swapTensor_smul, smul_comm (5 : ℝ) (t ^ 3) (colorSymmetricCube x)]

#print axioms orderedH3Tensor_smul

section Operators
variable {A : Type*} [Ring A] [Algebra ℝ A]

def coreZ (K : TrialColor → SpaceIndex → A) (x : TrialCoordinates) : A :=
  ∑ a : TrialColor, ∑ i : SpaceIndex, x i a • K a i

def coreY (K : TrialColor → SpaceIndex → A) (x : TrialCoordinates) : A :=
  (1 / Real.sqrt 2 : ℝ) • coreZ K x

def colorEntry (K : TrialColor → SpaceIndex → A) (x : TrialCoordinates) (d c : TrialColor) : A :=
  ∑ i : SpaceIndex, x i d • K c i

private def colorSquare (K : TrialColor → SpaceIndex → A) (x : TrialCoordinates) : A :=
  ∑ d : TrialColor, ∑ c ∈ Finset.Ioi d, (colorEntry K x d c - colorEntry K x c d) ^ 2

private def phiNumerator (s : ℝ) (Z B : A) : A :=
  (((160 * s : ℝ) • (1 : A)) - Z ^ 2 - B) * Z

private theorem phiNumerator_smul (t s : ℝ) (Z B : A) :
    phiNumerator (t ^ 2 * s) (t • Z) (t ^ 2 • B) = t ^ 3 • phiNumerator s Z B := by
  have h : 160 * (t ^ 2 * s) = t ^ 2 * (160 * s) := by ring
  unfold phiNumerator
  rw [h, mul_smul, smul_pow, ← smul_sub, ← smul_sub, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, ← pow_succ]

/-- The ordered color square expression acts on Z on the left. -/
def phiOperator (K : TrialColor → SpaceIndex → A) (x : TrialCoordinates) : A :=
  (1 / Real.sqrt 2 : ℝ) • phiNumerator (invariantS x) (coreZ K x) (colorSquare K x)

private def h3Contraction (K : TrialColor → SpaceIndex → A) (T : Tensor TrialColor SpaceIndex) : A :=
  ∑ a : TrialColor, ∑ b : TrialColor, ∑ c : TrialColor,
    ∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ k : SpaceIndex,
      T a b c (i, j, k) • (K a i * K b j * K c k)

private theorem h3Contraction_smul (K : TrialColor → SpaceIndex → A) (t : ℝ)
    (T : Tensor TrialColor SpaceIndex) : h3Contraction K (t • T) = t • h3Contraction K T := by
  simp only [h3Contraction, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- The tensor coefficients multiply each ordered product without permuting Fock factors. -/
def h3Operator (K : TrialColor → SpaceIndex → A) (x : TrialCoordinates) : A :=
  (1 / (2 * Real.sqrt 2 * 330) : ℝ) • h3Contraction K (orderedH3Tensor x)

def familyOperator (K : TrialColor → SpaceIndex → A) (f : Family)
    (p : ℕ) (x : TrialCoordinates) : A :=
  coreY K x ^ p * (match f with
    | .S => 1
    | .Phi => phiOperator K x
    | .H3 => h3Operator K x)

private theorem coreZ_smul (K : TrialColor → SpaceIndex → A) (t : ℝ) (x : TrialCoordinates) :
    coreZ K (t • x) = t • coreZ K x := by
  simp only [coreZ, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

private theorem coreY_smul (K : TrialColor → SpaceIndex → A) (t : ℝ) (x : TrialCoordinates) :
    coreY K (t • x) = t • coreY K x :=
  (congrArg (fun Z : A => (1 / Real.sqrt 2 : ℝ) • Z) (coreZ_smul K t x)).trans (smul_comm _ _ _)

private theorem colorEntry_smul (K : TrialColor → SpaceIndex → A) (t : ℝ) (x : TrialCoordinates)
    (a b : TrialColor) : colorEntry K (t • x) a b = t • colorEntry K x a b := by
  simp only [colorEntry, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

private theorem colorSquare_smul (K : TrialColor → SpaceIndex → A) (t : ℝ) (x : TrialCoordinates) :
    colorSquare K (t • x) = t ^ 2 • colorSquare K x := by
  simp only [colorSquare, colorEntry_smul, ← smul_sub, smul_pow, Finset.smul_sum]

private theorem phiOperator_smul (K : TrialColor → SpaceIndex → A) (t : ℝ) (x : TrialCoordinates) :
    phiOperator K (t • x) = t ^ 3 • phiOperator K x := by
  simp only [phiOperator, invariantS_smul, coreZ_smul, colorSquare_smul, phiNumerator_smul]
  exact smul_comm _ _ _

private theorem h3Operator_smul (K : TrialColor → SpaceIndex → A) (t : ℝ) (x : TrialCoordinates) :
    h3Operator K (t • x) = t ^ 3 • h3Operator K x := by
  simp only [h3Operator, orderedH3Tensor_smul, h3Contraction_smul]
  exact smul_comm _ _ _

theorem familyOperator_smul (K : TrialColor → SpaceIndex → A) (f : Family) (p : ℕ)
    (t : ℝ) (x : TrialCoordinates) :
    familyOperator K f p (t • x) = t ^ (f.degree + p) • familyOperator K f p x := by
  cases f <;> simp only [familyOperator, coreY_smul, smul_pow, Family.degree, zero_add, mul_one,
    phiOperator_smul, h3Operator_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    pow_add]

#print axioms familyOperator_smul
end Operators

/-- The original Majorana bilinear with cyclic color slots and t = √2 θ. -/
def originalTrialK (M : AlgebraData 2) (a : TrialColor) (i : SpaceIndex) :
    Fermion 2 →L[ℂ] Fermion 2 :=
  Complex.I • ∑ α : SpinIndex, ∑ β : SpinIndex, (M.gamma i α β : ℂ) •
    (((Real.sqrt 2 : ℝ) • M.theta α (a + 1 : TrialColor)) * ((Real.sqrt 2 : ℝ) • M.theta β (a + 2 : TrialColor)))

/-- Assemble the fixed trial cores in the original Fock carrier, with an explicit seed. -/
def originalTrialCore (M : AlgebraData 2) (v : Fermion 2) (f : Family) (p : ℕ)
    (X : Boson 2) : Fermion 2 :=
  familyOperator (fun a i => (originalTrialK M a i).restrictScalars ℝ) f p (trialCoordinates X) v

theorem originalTrialCore_smul (M : AlgebraData 2) (v : Fermion 2) (f : Family) (p : ℕ)
    (t : ℝ) (X : Boson 2) :
    originalTrialCore M v f p (t • X) = t ^ (f.degree + p) • originalTrialCore M v f p X := by
  rw [originalTrialCore, trialCoordinates_smul, familyOperator_smul]
  rfl

#print axioms originalTrialCore_smul

theorem originalTrialCore_linear (M : AlgebraData 2) (v : Fermion 2) (X : Boson 2) :
    originalTrialCore M v .S 1 X =
      coreY (fun a i => (originalTrialK M a i).restrictScalars ℝ) (trialCoordinates X) v := by
  simp only [originalTrialCore, familyOperator, pow_one, mul_one]

#print axioms originalTrialCore_linear
end
end FCP.BFSSFixed52
