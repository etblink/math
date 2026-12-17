import diagnostics.Fixed52ExchangeChunks.ColorSquareBinding
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52H3Trace

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52H3ColorTensor
noncomputable section

open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSFixed52ColorSquareBinding
open scoped BigOperators

open private colorSymmetricCube traceInsertion swapTensor in orderedH3Tensor
open private delta in traceInsertion

abbrev Triple := Col × Col × Col
abbrev Cube := Col → Col → Col → ℝ

def weight (R : ColorMatrixR) (a b c : Col) (p : Triple) : ℝ :=
  R a p.1 * R b p.2.1 * R c p.2.2

def rotate3 (R : ColorMatrixR) (T : Cube) (a b c : Col) : ℝ :=
  ∑ p : Triple, weight R a b c p * T p.1 p.2.1 p.2.2

def rotate1 (R : ColorMatrixR) (v : Col → ℝ) (a : Col) : ℝ :=
  ∑ d : Col, R a d * v d

def pureCube (u v w : Col → ℝ) : Cube := fun a b c => u a * v b * w c

theorem rotate3_pure (R : ColorMatrixR) (u v w : Col → ℝ) (a b c : Col) :
    rotate3 R (pureCube u v w) a b c =
      pureCube (rotate1 R u) (rotate1 R v) (rotate1 R w) a b c := by
  simp only [rotate3, weight, pureCube, rotate1, Fintype.sum_prod_type]
  calc
    _ = ∑ d : Col, ∑ e : Col, ∑ f : Col,
        (R a d * u d) * ((R b e * v e) * (R c f * w f)) := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ = ∑ d : Col, (R a d * u d) *
        ((∑ e : Col, R b e * v e) * (∑ f : Col, R c f * w f)) := by
      apply Finset.sum_congr rfl
      intro d _
      calc
        _ = ∑ e : Col, (R a d * u d) *
            ((R b e * v e) * (∑ f : Col, R c f * w f)) := by
          apply Finset.sum_congr rfl
          intro e _
          simp only [Finset.mul_sum]
        _ = _ := by
          rw [Finset.sum_mul, Finset.mul_sum]
    _ = _ := by
      rw [← Finset.sum_mul, ← mul_assoc]

private theorem rotate3_add (R : ColorMatrixR) (T U : Cube) (a b c : Col) :
    rotate3 R (fun d e f => T d e f + U d e f) a b c =
      rotate3 R T a b c + rotate3 R U a b c := by
  simp only [rotate3, mul_add, Finset.sum_add_distrib]

private theorem rotate3_sub (R : ColorMatrixR) (T U : Cube) (a b c : Col) :
    rotate3 R (fun d e f => T d e f - U d e f) a b c =
      rotate3 R T a b c - rotate3 R U a b c := by
  simp only [rotate3, mul_sub, Finset.sum_sub_distrib]

private theorem rotate3_scale (R : ColorMatrixR) (T : Cube) (z : ℝ) (a b c : Col) :
    rotate3 R (fun d e f => z * T d e f) a b c =
      z * rotate3 R T a b c := by
  simp only [rotate3, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem rotate3_sum {I : Type*} [Fintype I] (R : ColorMatrixR)
    (T : I → Cube) (a b c : Col) :
    rotate3 R (fun d e f => ∑ i : I, T i d e f) a b c =
      ∑ i : I, rotate3 R (T i) a b c := by
  simp only [rotate3, Finset.mul_sum]
  exact Finset.sum_comm

private def symCube (u v w : Col → ℝ) : Cube :=
  fun a b c => pureCube u v w a b c + pureCube u w v a b c +
    pureCube v u w a b c + pureCube w u v a b c +
    pureCube v w u a b c + pureCube w v u a b c

private theorem literal_cube (x : TrialCoordinates) (i j k : SpaceIndex) (a b c : Col) :
    colorSymmetricCube x a b c (i,j,k) = symCube (x i) (x j) (x k) a b c := by
  simp only [colorSymmetricCube, symCube, pureCube]
  ring

theorem rotate3_symCube (R : ColorMatrixR) (u v w : Col → ℝ) (a b c : Col) :
    rotate3 R (symCube u v w) a b c =
      symCube (rotate1 R u) (rotate1 R v) (rotate1 R w) a b c := by
  unfold symCube
  simp only [rotate3_add, rotate3_pure]

theorem colorCube_covariant (R : ColorMatrixR) {x y : TrialCoordinates}
    (hxy : RotatedCoordinates R x y) (i j k : SpaceIndex) (a b c : Col) :
    colorSymmetricCube y a b c (i,j,k) =
      rotate3 R (fun d e f => colorSymmetricCube x d e f (i,j,k)) a b c := by
  have h (l : SpaceIndex) : y l = rotate1 R (x l) := funext (hxy l)
  simp only [literal_cube, h, rotate3_symCube]

private def tr (T : Cube) (c : Col) : ℝ := ∑ d : Col, T d d c

private theorem diagonal_sum (v : Col → Col → ℝ) (a : Col) :
    (∑ b : Col, (if a = b then 1 else 0 : ℝ) * v a b) = v a a := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]

theorem trace_rotate3 (R : ColorMatrixR) (hc : ColumnOrthogonal R)
    (T : Cube) (c : Col) :
    tr (rotate3 R T) c = rotate1 R (tr T) c := by
  change ∀ a b : Col, (∑ d : Col, R d a * R d b) = if a = b then 1 else 0 at hc
  unfold tr rotate1
  calc
    _ = ∑ p : Triple, ∑ a : Col, weight R a a c p * T p.1 p.2.1 p.2.2 := by
      unfold rotate3
      exact Finset.sum_comm
    _ = ∑ p : Triple, (if p.1 = p.2.1 then 1 else 0 : ℝ) *
        (R c p.2.2 * T p.1 p.2.1 p.2.2) := by
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ∑ a : Col, (R a p.1 * R a p.2.1) *
            (R c p.2.2 * T p.1 p.2.1 p.2.2) := by
          apply Finset.sum_congr rfl
          intro a _
          simp only [weight]
          ring
        _ = _ := by
          rw [← Finset.sum_mul, hc]
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      -- Contract the two repeated color indices with a typed delta.
      calc
        _ = ∑ b : Col, ∑ a : Col, ∑ f : Col,
            (if a = b then 1 else 0 : ℝ) * (R c f * T a b f) := rfl
        _ = ∑ b : Col, ∑ f : Col, ∑ a : Col,
            (if a = b then 1 else 0 : ℝ) * (R c f * T a b f) := by
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.sum_comm
        _ = ∑ b : Col, ∑ f : Col, R c f * T b b f := by
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro f _
          simpa only [eq_comm] using diagonal_sum (fun d a => R c f * T a d f) b
        _ = _ := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]

private def insertFirst (v : Col → ℝ) : Cube :=
  fun a b c => delta a b * v c

theorem rotate3_insertFirst (R : ColorMatrixR) (hr : RowOrthogonal R)
    (v : Col → ℝ) (a b c : Col) :
    rotate3 R (insertFirst v) a b c = delta a b * rotate1 R v c := by
  change ∀ a b : Col, (∑ d : Col, R a d * R b d) = if a = b then 1 else 0 at hr
  calc
    _ = ∑ d : Col, ∑ e : Col, ∑ f : Col,
        (if d = e then 1 else 0 : ℝ) * ((R a d * R b e) * (R c f * v f)) := by
      simp only [rotate3, weight, insertFirst, delta, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ = ∑ d : Col, ∑ f : Col, ∑ e : Col,
        (if d = e then 1 else 0 : ℝ) * ((R a d * R b e) * (R c f * v f)) := by
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = ∑ d : Col, ∑ f : Col, (R a d * R b d) * (R c f * v f) := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro f _
      exact diagonal_sum (fun d e => (R a d * R b e) * (R c f * v f)) d
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hr a b, delta, rotate1]

private theorem rotate3_swap23 (R : ColorMatrixR) (T : Cube) (a b c : Col) :
    rotate3 R (fun d e f => T d f e) a b c = rotate3 R T a c b := by
  simp only [rotate3, weight, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

private theorem rotate3_cycle (R : ColorMatrixR) (T : Cube) (a b c : Col) :
    rotate3 R (fun d e f => T e f d) a b c = rotate3 R T b c a := by
  simp only [rotate3, weight, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro d _
  ring

def traceColor (T : Cube) : Cube :=
  fun a b c => insertFirst (tr T) a b c +
    insertFirst (tr T) a c b + insertFirst (tr T) b c a

theorem traceColor_covariant (R : ColorMatrixR) (hc : ColumnOrthogonal R)
    (hr : RowOrthogonal R) (T : Cube) (a b c : Col) :
    traceColor (rotate3 R T) a b c = rotate3 R (traceColor T) a b c := by
  unfold traceColor
  rw [rotate3_add, rotate3_add]
  rw [rotate3_swap23 R (insertFirst (tr T)) a b c,
    rotate3_cycle R (insertFirst (tr T)) a b c]
  rw [rotate3_insertFirst R hr (tr T) a b c,
    rotate3_insertFirst R hr (tr T) a c b,
    rotate3_insertFirst R hr (tr T) b c a]
  simp only [insertFirst, trace_rotate3 R hc]

private def projected (T : Cube) : Cube := fun a b c => 5 * T a b c - traceColor T a b c

theorem projected_covariant (R : ColorMatrixR) (hc : ColumnOrthogonal R)
    (hr : RowOrthogonal R) (T : Cube) (a b c : Col) :
    projected (rotate3 R T) a b c = rotate3 R (projected T) a b c := by
  unfold projected
  simp only [rotate3_sub, rotate3_scale, traceColor_covariant R hc hr]

private theorem projected_literal (x : TrialCoordinates) (i j k : SpaceIndex)
    (a b c : Col) :
    ((5 : ℝ) • colorSymmetricCube x - traceInsertion (colorSymmetricCube x)) a b c (i,j,k) =
      projected (fun d e f => colorSymmetricCube x d e f (i,j,k)) a b c := rfl

theorem h3ProjectedTrace_color (R : ColorMatrixR) (hc : ColumnOrthogonal R)
    (hr : RowOrthogonal R) {x y : TrialCoordinates} (hxy : RotatedCoordinates R x y)
    (a b c : Col) (k : SpaceIndex) :
    h3ProjectedTrace y a b c k =
      rotate3 R (fun d e f => h3ProjectedTrace x d e f k) a b c := by
  unfold h3ProjectedTrace
  simp only [projected_literal, colorCube_covariant R hxy]
  rw [rotate3_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact projected_covariant R hc hr _ a b c

theorem orderedH3Tensor_color (R : ColorMatrixR) (hc : ColumnOrthogonal R)
    (hr : RowOrthogonal R) {x y : TrialCoordinates} (hxy : RotatedCoordinates R x y)
    (a b c : Col) (i j k : SpaceIndex) :
    orderedH3Tensor y a b c (i,j,k) =
      rotate3 R (fun d e f => orderedH3Tensor x d e f (i,j,k)) a b c := by
  simp only [orderedH3Tensor_trace_formula, rotate3_add, rotate3_scale,
    h3ProjectedTrace_color R hc hr hxy]

#print axioms rotate3_pure
#print axioms rotate3_symCube
#print axioms colorCube_covariant
#print axioms trace_rotate3
#print axioms rotate3_insertFirst
#print axioms traceColor_covariant
#print axioms projected_covariant
#print axioms h3ProjectedTrace_color
#print axioms orderedH3Tensor_color

end
end FCP.BFSSFixed52H3ColorTensor
