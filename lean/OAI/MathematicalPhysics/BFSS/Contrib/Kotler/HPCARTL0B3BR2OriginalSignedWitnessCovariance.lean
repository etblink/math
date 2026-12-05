import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B3AR3OriginalPlaneColorSum

/-!
ART-L0B3B R2: contract the qualified ordered planes with the signed
original epsilon tensor. Separate scalar casting, finite-sum
reordering and source specialization. No new gauge representation.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0B3BR2
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSHPCARTL0B3AR3
open FCP.BFSSHPCARTL0B2B

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2
private abbrev Col := ColorIndex 2

/-- Four finite sums on the actual Fock vector carrier. -/
theorem fourColor_sum_swap (f : Col → Col → Col → Col → Fermion 2) :
    (∑ b : Col, ∑ c : Col, ∑ B : Col, ∑ C : Col, f b c B C) =
    ∑ B : Col, ∑ C : Col, ∑ b : Col, ∑ c : Col, f b c B C := by
  calc
    _ = ∑ b : Col, ∑ B : Col, ∑ c : Col, ∑ C : Col, f b c B C := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = ∑ B : Col, ∑ b : Col, ∑ c : Col, ∑ C : Col, f b c B C :=
      Finset.sum_comm
    _ = ∑ B : Col, ∑ b : Col, ∑ C : Col, ∑ c : Col, f b c B C := by
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro B _
      exact Finset.sum_comm

#print axioms fourColor_sum_swap

/-- Lift an arbitrary scalar pair-contraction equality to the genuine
Fock vector carrier before binding any source operators. -/
theorem signedPair_eval_contract
    (e : Col → Col → Col → ℂ) (R : Col → Col → ℂ)
    (h : ∀ a B C : Col,
      (∑ b : Col, ∑ c : Col, e a b c * (R B b * R C c)) =
        ∑ A : Col, R A a * e A B C)
    (a : Col) (X : Col → Col → Fermion 2) :
    (∑ b : Col, ∑ c : Col, e a b c •
      (∑ B : Col, ∑ C : Col, (R B b * R C c) • X B C)) =
      ∑ A : Col, R A a • (∑ B : Col, ∑ C : Col, e A B C • X B C) := by
  calc
    _ = ∑ b : Col, ∑ c : Col, ∑ B : Col, ∑ C : Col,
          (e a b c * (R B b * R C c)) • X B C := by
      simp only [Finset.smul_sum, smul_smul]
    _ = ∑ B : Col, ∑ C : Col, ∑ b : Col, ∑ c : Col,
          (e a b c * (R B b * R C c)) • X B C :=
      fourColor_sum_swap _
    _ = ∑ B : Col, ∑ C : Col,
          (∑ b : Col, ∑ c : Col, e a b c * (R B b * R C c)) • X B C := by
      simp only [Finset.sum_smul]
    _ = ∑ B : Col, ∑ C : Col,
          (∑ A : Col, R A a * e A B C) • X B C := by
      simp only [h]
    _ = ∑ B : Col, ∑ C : Col, ∑ A : Col,
          (R A a * e A B C) • X B C := by
      simp only [Finset.sum_smul]
    _ = ∑ B : Col, ∑ A : Col, ∑ C : Col,
          (R A a * e A B C) • X B C := by
      apply Finset.sum_congr rfl
      intro B _
      exact Finset.sum_comm
    _ = ∑ A : Col, ∑ B : Col, ∑ C : Col,
          (R A a * e A B C) • X B C := Finset.sum_comm
    _ = _ := by
      simp only [Finset.smul_sum, smul_smul]

#print axioms signedPair_eval_contract

/-- Original real epsilon and original adjoint coefficients, cast once. -/
def epsilonCoeff (a b c : Col) : ℂ :=
  (FCP.BFSSSU2.epsilon3 a b c : ℝ)

def colorCoeff (g : GaugeGroup 2) (B b : Col) : ℂ :=
  (sourceRealCoeff g B b : ℝ)

/-- Cast the qualified real scalar contraction, without Fock operators. -/
theorem originalEpsilonPair_complex (g : GaugeGroup 2) (a B C : Col) :
    (∑ b : Col, ∑ c : Col,
      epsilonCoeff a b c * (colorCoeff g B b * colorCoeff g C c)) =
      ∑ A : Col, colorCoeff g A a * epsilonCoeff A B C := by
  have h := congrArg (fun x : ℝ => (x : ℂ))
    (originalAdjoint_epsilonPair g a B C)
  simpa only [epsilonCoeff, colorCoeff, sourceRealCoeff,
    Complex.ofReal_sum, Complex.ofReal_mul, mul_assoc] using h

#print axioms originalEpsilonPair_complex

/-- Ordered signed fermionic color vector on the original Fock carrier.
Its spin-symmetrized quarter is the ART witness. -/
def orderedWitness (j k : Fin 8) (s t : Fin 2) (a : Col) : Op :=
  ∑ b : Col, ∑ c : Col, epsilonCoeff a b c • sourcePlane j k s t b c

theorem orderedWitness_eval (j k : Fin 8) (s t : Fin 2) (a : Col)
    (ψ : Fermion 2) :
    orderedWitness j k s t a ψ =
      ∑ b : Col, ∑ c : Col, epsilonCoeff a b c • sourcePlane j k s t b c ψ := by
  unfold orderedWitness
  simp only [sum_apply, smul_apply]

#print axioms orderedWitness_eval

/-- Abstract the unitary action and plane family on the actual carrier
so that source specialization does not reopen nested source terms. -/
theorem orderedWitness_transport_eval
    (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2)
    (P : Col → Col → Op) (e : Col → Col → Col → ℂ)
    (R : Col → Col → ℂ)
    (hp : ∀ b c : Col, ∀ ψ : Fermion 2,
      U (P b c ψ) = ∑ B : Col, ∑ C : Col,
        (R B b * R C c) • P B C (U ψ))
    (h : ∀ a B C : Col,
      (∑ b : Col, ∑ c : Col, e a b c * (R B b * R C c)) =
        ∑ A : Col, R A a * e A B C)
    (a : Col) (ψ : Fermion 2) :
    U (∑ b : Col, ∑ c : Col, e a b c • P b c ψ) =
      ∑ A : Col, R A a • (∑ B : Col, ∑ C : Col, e A B C • P B C (U ψ)) := by
  calc
    _ = ∑ b : Col, ∑ c : Col, e a b c • U (P b c ψ) := by
      simp only [map_sum, map_smul]
    _ = ∑ b : Col, ∑ c : Col, e a b c •
          (∑ B : Col, ∑ C : Col, (R B b * R C c) • P B C (U ψ)) := by
      simp only [hp]
    _ = _ := signedPair_eval_contract e R h a (fun B C => P B C (U ψ))

#print axioms orderedWitness_transport_eval

/-- Signed sum of the canonical planes on the rotated source axes. -/
def rotatedOrderedWitness (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (a : Col) : Op :=
  ∑ b : Col, ∑ c : Col, epsilonCoeff a b c • rotatedPlane g j k s t b c

theorem rotatedOrderedWitness_eval (g : GaugeGroup 2) (j k : Fin 8)
    (s t : Fin 2) (a : Col) (ψ : Fermion 2) :
    rotatedOrderedWitness g j k s t a ψ =
      ∑ b : Col, ∑ c : Col, epsilonCoeff a b c • rotatedPlane g j k s t b c ψ := by
  unfold rotatedOrderedWitness
  simp only [sum_apply, smul_apply]

#print axioms rotatedOrderedWitness_eval

/-- Contract the rotated planes at an arbitrary Fock vector, with no
gauge unitary inside the coefficient or operator expansion. -/
theorem rotatedOrderedWitness_eval_contract
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (a : Col) (ψ : Fermion 2) :
    rotatedOrderedWitness g j k s t a ψ =
      ∑ A : Col, colorCoeff g A a • orderedWitness j k s t A ψ := by
  calc
    _ = ∑ b : Col, ∑ c : Col, epsilonCoeff a b c •
          rotatedPlane g j k s t b c ψ :=
      rotatedOrderedWitness_eval g j k s t a ψ
    _ = ∑ b : Col, ∑ c : Col, epsilonCoeff a b c •
          (∑ B : Col, ∑ C : Col, (colorCoeff g B b * colorCoeff g C c) •
            sourcePlane j k s t B C ψ) := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply congrArg (fun v : Fermion 2 => epsilonCoeff a b c • v)
      unfold colorCoeff
      exact rotatedPlane_eval_color_sum g j k s t b c ψ
    _ = ∑ A : Col, colorCoeff g A a •
          (∑ B : Col, ∑ C : Col, epsilonCoeff A B C • sourcePlane j k s t B C ψ) :=
      signedPair_eval_contract epsilonCoeff (colorCoeff g)
        (originalEpsilonPair_complex g) a (fun B C => sourcePlane j k s t B C ψ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      exact congrArg (fun v : Fermion 2 => colorCoeff g A a • v)
        (orderedWitness_eval j k s t A ψ).symm

#print axioms rotatedOrderedWitness_eval_contract

/-- Transport the signed sum first, reusing the already qualified
plane forward identity without its double color expansion. -/
theorem orderedWitness_forward
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (a : Col) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (orderedWitness j k s t a ψ) =
      rotatedOrderedWitness g j k s t a
        (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) := by
  simp only [orderedWitness_eval, rotatedOrderedWitness_eval, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  exact congrArg (fun v : Fermion 2 => epsilonCoeff a b c • v)
    (sourcePlane_forward g j k s t b c ψ)

#print axioms orderedWitness_forward

/-- Original ordered witness transforms by the actual signed color vector. -/
theorem originalOrderedWitness_covariant
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (a : Col) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (orderedWitness j k s t a ψ) =
      ∑ A : Col, colorCoeff g A a •
        orderedWitness j k s t A
          (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) := by
  calc
    _ = rotatedOrderedWitness g j k s t a
          (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) :=
      orderedWitness_forward g j k s t a ψ
    _ = _ := rotatedOrderedWitness_eval_contract g j k s t a
      (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ)

#print axioms originalOrderedWitness_covariant

/-- ART spin-symmetric witness, with the literal normalization 1/4. -/
def sourceSignedWitness (j k : Fin 8) (s t : Fin 2) (a : Col) : Op :=
  (1 / 4 : ℂ) • (orderedWitness j k s t a + orderedWitness k j t s a)

theorem sourceSignedWitness_eval (j k : Fin 8) (s t : Fin 2)
    (a : Col) (ψ : Fermion 2) :
    sourceSignedWitness j k s t a ψ =
      (1 / 4 : ℂ) • (orderedWitness j k s t a ψ + orderedWitness k j t s a ψ) := by
  unfold sourceSignedWitness
  simp only [smul_apply, add_apply]

#print axioms sourceSignedWitness_eval

/-- Coefficient-independent linear combination of two color vectors. -/
theorem colorVector_combine_eval
    (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2)
    (P Q : Col → Op) (R : Col → Col → ℂ) (z : ℂ)
    (hp : ∀ a : Col, ∀ φ : Fermion 2, U (P a φ) = ∑ A : Col, R A a • P A (U φ))
    (hq : ∀ a : Col, ∀ φ : Fermion 2, U (Q a φ) = ∑ A : Col, R A a • Q A (U φ))
    (a : Col) (ψ : Fermion 2) :
    U (z • (P a ψ + Q a ψ)) =
      ∑ A : Col, R A a • (z • (P A (U ψ) + Q A (U ψ))) := by
  calc
    _ = z • ((∑ A : Col, R A a • P A (U ψ)) +
          ∑ A : Col, R A a • Q A (U ψ)) := by
      simp only [map_smul, map_add, hp, hq]
    _ = ∑ A : Col, z • (R A a • P A (U ψ) + R A a • Q A (U ψ)) := by
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      simp only [smul_add, smul_smul, mul_comm z (R A a)]

#print axioms colorVector_combine_eval

/-- The normalized symmetric physical witness has genuine original
color covariance; the bosonic invariant multiplier is a later gate. -/
theorem originalSignedWitness_covariant
    (g : GaugeGroup 2) (j k : Fin 8) (s t : Fin 2)
    (a : Col) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g
      (sourceSignedWitness j k s t a ψ) =
      ∑ A : Col, colorCoeff g A a •
        sourceSignedWitness j k s t A
          (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g ψ) := by
  simp only [sourceSignedWitness_eval]
  exact colorVector_combine_eval
    (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom g)
    (orderedWitness j k s t) (orderedWitness k j t s) (colorCoeff g)
    (1 / 4 : ℂ) (originalOrderedWitness_covariant g j k s t)
    (originalOrderedWitness_covariant g k j t s) a ψ

#print axioms originalSignedWitness_covariant

end
end FCP.BFSSHPCARTL0B3BR2
