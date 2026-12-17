import diagnostics.Fixed52ExchangeChunks.H3ColorTensor
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52H3Covariance

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52H3OrderedBinding
noncomputable section

open OAI.BFSSQuantum FCP.BFSSFixed52
open FCP.BFSSFixed52ColorSquareBinding FCP.BFSSFixed52H3ColorTensor
open scoped BigOperators

open private h3Contraction in h3Operator

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Ordered products retain the three distinct operator slots. -/
def orderedProduct (P Q V : Col → A) (p : Triple) : A :=
  P p.1 * Q p.2.1 * V p.2.2

private theorem weighted_product (s t u : ℝ) (X Y Z : A) :
    (s • X) * (t • Y) * (u • Z) = (s * t * u) • (X * Y * Z) := by
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    mul_comm, mul_left_comm, mul_assoc]

theorem mixed_orderedProduct (R : ColorMatrixR) (P Q V : Col → A) (p : Triple) :
    orderedProduct (mix R P) (mix R Q) (mix R V) p =
      ∑ q : Triple, weight R q.1 q.2.1 q.2.2 p • orderedProduct P Q V q := by
  rcases p with ⟨d,e,f⟩
  simp only [orderedProduct, mix, weight, Fintype.sum_prod_type]
  calc
    _ = ∑ a : Col, (R a d • P a) *
        (∑ b : Col, R b e • Q b) * (∑ c : Col, R c f • V c) := by
      rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ a : Col, ∑ b : Col, (R a d • P a) *
        (R b e • Q b) * (∑ c : Col, R c f • V c) := by
      apply Finset.sum_congr rfl
      intro a _
      have he : (R a d • P a) * (∑ b : Col, R b e • Q b) =
          ∑ b : Col, (R a d • P a) * (R b e • Q b) := by
        rw [Finset.mul_sum]
      rw [he, Finset.sum_mul]
    _ = ∑ a : Col, ∑ b : Col, ∑ c : Col,
        (R a d • P a) * (R b e • Q b) * (R c f • V c) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      exact weighted_product _ _ _ _ _ _

def orderedContract (T : Cube) (P Q V : Col → A) : A :=
  ∑ p : Triple, T p.1 p.2.1 p.2.2 • orderedProduct P Q V p

/-- Move scalar color coefficients from the operators to the tensor.
No orthogonality or commutation of operator factors is required here. -/
theorem orderedContract_mix (R : ColorMatrixR) (T : Cube) (P Q V : Col → A) :
    orderedContract T (mix R P) (mix R Q) (mix R V) =
      orderedContract (rotate3 R T) P Q V := by
  calc
    _ = ∑ p : Triple, ∑ q : Triple,
        (T p.1 p.2.1 p.2.2 * weight R q.1 q.2.1 q.2.2 p) • orderedProduct P Q V q := by
      simp only [orderedContract, mixed_orderedProduct, Finset.smul_sum, smul_smul]
    _ = ∑ q : Triple, ∑ p : Triple,
        (weight R q.1 q.2.1 q.2.2 p * T p.1 p.2.1 p.2.2) • orderedProduct P Q V q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro p _
      rw [mul_comm]
    _ = _ := by
      simp only [orderedContract, rotate3, Finset.sum_smul]

abbrev SpatialTriple := SpaceIndex × SpaceIndex × SpaceIndex
abbrev LiteralTensor := Col → Col → Col → SpatialTriple → ℝ

private theorem literalContract_by_space (K : TrialColor → SpaceIndex → A)
    (T : LiteralTensor) :
    h3Contraction K T = ∑ q : SpatialTriple,
      orderedContract (fun a b c => T a b c q) (fun a => K a q.1)
        (fun b => K b q.2.1) (fun c => K c q.2.2) := by
  calc
    _ = ∑ p : Triple, ∑ q : SpatialTriple,
        T p.1 p.2.1 p.2.2 q •
          (K p.1 q.1 * K p.2.1 q.2.1 * K p.2.2 q.2.2) := by
      simp only [h3Contraction, Fintype.sum_prod_type]
    _ = ∑ q : SpatialTriple, ∑ p : Triple,
        T p.1 p.2.1 p.2.2 q •
          (K p.1 q.1 * K p.2.1 q.2.1 * K p.2.2 q.2.2) := Finset.sum_comm
    _ = _ := rfl

theorem h3Contraction_mixedK (R : ColorMatrixR) (K : TrialColor → SpaceIndex → A)
    (T S : LiteralTensor)
    (h : ∀ (a b c : Col) (q : SpatialTriple),
      S a b c q = rotate3 R (fun d e f => T d e f q) a b c) :
    h3Contraction (mixedK R K) T = h3Contraction K S := by
  rw [literalContract_by_space, literalContract_by_space]
  apply Finset.sum_congr rfl
  intro q _
  have hq : (fun a b c => S a b c q) =
      rotate3 R (fun d e f => T d e f q) :=
    funext (fun a => funext (fun b => funext (fun c => h a b c q)))
  rw [hq]
  exact orderedContract_mix R (fun a b c => T a b c q)
    (fun a => K a q.1) (fun b => K b q.2.1) (fun c => K c q.2.2)

theorem h3Operator_mixedK (R : ColorMatrixR) (hc : ColumnOrthogonal R)
    (hr : RowOrthogonal R) (K : TrialColor → SpaceIndex → A)
    {x y : TrialCoordinates} (hxy : RotatedCoordinates R x y) :
    h3Operator (mixedK R K) x = h3Operator K y := by
  unfold h3Operator
  have h := h3Contraction_mixedK R K (orderedH3Tensor x) (orderedH3Tensor y)
    (fun a b c q => orderedH3Tensor_color R hc hr hxy a b c q.1 q.2.1 q.2.2)
  rw [h]

theorem h3Family_mixedK (R : ColorMatrixR) (hc : ColumnOrthogonal R)
    (hr : RowOrthogonal R) (K : TrialColor → SpaceIndex → A)
    {x y : TrialCoordinates} (hxy : RotatedCoordinates R x y) (p : ℕ) :
    familyOperator (mixedK R K) .H3 p x = familyOperator K .H3 p y := by
  simp only [familyOperator, coreY, coreZ_mixedK R K hxy,
    h3Operator_mixedK R hc hr K hxy]

theorem allFamilies_mixedK (R : ColorMatrixR) (hc : ColumnOrthogonal R)
    (hr : RowOrthogonal R) (K : TrialColor → SpaceIndex → A)
    {x y : TrialCoordinates} (hxy : RotatedCoordinates R x y)
    (hs : invariantS x = invariantS y) (f : Family) (p : ℕ) :
    familyOperator (mixedK R K) f p x = familyOperator K f p y := by
  cases f with
  | S => exact (lowFamilies_mixedK R hc hr K hxy hs p).1
  | Phi => exact (lowFamilies_mixedK R hc hr K hxy hs p).2
  | H3 => exact h3Family_mixedK R hc hr K hxy p

#print axioms mixed_orderedProduct
#print axioms orderedContract_mix
#print axioms h3Contraction_mixedK
#print axioms h3Operator_mixedK
#print axioms h3Family_mixedK
#print axioms allFamilies_mixedK

end
end FCP.BFSSFixed52H3OrderedBinding
