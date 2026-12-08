import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52H3Trace
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaCovariance
import Batteries.Tactic.OpenPrivate

/-! Ordered H3 operator contraction under orthogonal spatial transport. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum
open scoped BigOperators Matrix

open private h3Contraction in h3Operator

variable {A : Type*} [Ring A] [Algebra ℝ A]

private def mixedColumn (O : Matrix SpaceIndex SpaceIndex ℝ) (P : SpaceIndex → A)
    (j : SpaceIndex) : A := ∑ k, O k j • P k

private def orderedPair (P Q : SpaceIndex → A) : A := ∑ i, P i * Q i

private theorem delta_weight_sum (i : SpaceIndex) (r : ℝ) (F : SpaceIndex → A) :
    (∑ j : SpaceIndex, ((if i = j then 1 else 0) * r) • F j) = r • F i := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

private theorem first_trace (P Q R : SpaceIndex → A) (v : SpaceIndex → ℝ) :
    (∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ k : SpaceIndex,
      ((if i = j then 1 else 0) * v k) • (P i * Q j * R k)) =
      ∑ k : SpaceIndex, v k • (orderedPair P Q * R k) := by
  calc
    _ = ∑ i : SpaceIndex, ∑ k : SpaceIndex, v k • (P i * Q i * R k) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      exact delta_weight_sum i (v k) (fun j => P i * Q j * R k)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [orderedPair, Finset.sum_mul, Finset.smul_sum]

private theorem middle_trace (P Q R : SpaceIndex → A) (v : SpaceIndex → ℝ) :
    (∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ k : SpaceIndex,
      ((if i = k then 1 else 0) * v j) • (P i * Q j * R k)) =
      ∑ j : SpaceIndex, v j • (∑ i : SpaceIndex, P i * Q j * R i) := by
  calc
    _ = ∑ i : SpaceIndex, ∑ j : SpaceIndex, v j • (P i * Q j * R i) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact delta_weight_sum i (v j) (fun k => P i * Q j * R k)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.smul_sum]

private theorem last_trace (P Q R : SpaceIndex → A) (v : SpaceIndex → ℝ) :
    (∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ k : SpaceIndex,
      ((if j = k then 1 else 0) * v i) • (P i * Q j * R k)) =
      ∑ i : SpaceIndex, v i • (P i * orderedPair Q R) := by
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j : SpaceIndex, v i • (P i * Q j * R j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact delta_weight_sum j (v i) (fun k => P i * Q j * R k)
    _ = _ := by
      rw [orderedPair, Finset.mul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc]

private def traceTriple (P Q R : SpaceIndex → A) (v : SpaceIndex → ℝ) : A :=
  (∑ k : SpaceIndex, v k • (orderedPair P Q * R k)) +
    (∑ j : SpaceIndex, v j • (∑ i : SpaceIndex, P i * Q j * R i)) +
    (∑ i : SpaceIndex, v i • (P i * orderedPair Q R))

private theorem literalTriple_trace (K : TrialColor → SpaceIndex → A) (x : TrialCoordinates)
    (a b c : TrialColor) :
    (∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ k : SpaceIndex,
      orderedH3Tensor x a b c (i, j, k) • (K a i * K b j * K c k)) =
      traceTriple (K a) (K b) (K c) (h3ProjectedTrace x a b c) := by
  simp only [orderedH3Tensor_trace_formula, add_smul, Finset.sum_add_distrib,
    first_trace, middle_trace, last_trace, traceTriple]

private theorem mixed_vector {O : Matrix SpaceIndex SpaceIndex ℝ}
    (hO : O * O.transpose = 1) (v w : SpaceIndex → ℝ)
    (P : SpaceIndex → A) (hw : w = v ᵥ* O) :
    (∑ j : SpaceIndex, w j • mixedColumn O P j) = ∑ k : SpaceIndex, v k • P k := by
  simp only [mixedColumn, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_smul]
  congr 1
  change (w ᵥ* O.transpose) k = v k
  rw [hw, Matrix.vecMul_vecMul, hO, Matrix.vecMul_one]

private theorem mixed_pair_middle {O : Matrix SpaceIndex SpaceIndex ℝ}
    (hO : O * O.transpose = 1) (P Q : SpaceIndex → A) (B : A) :
    (∑ j : SpaceIndex, mixedColumn O P j * B * mixedColumn O Q j) =
      ∑ k : SpaceIndex, P k * B * Q k := by
  have orth (k l : SpaceIndex) :
      (∑ j : SpaceIndex, O k j * O l j) = if k = l then 1 else 0 := by
    have h := congrArg (fun M : Matrix SpaceIndex SpaceIndex ℝ => M k l) hO
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  calc
    _ = ∑ j : SpaceIndex, ∑ k : SpaceIndex, ∑ l : SpaceIndex,
        (O k j * O l j) • (P k * B * Q l) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold mixedColumn
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      rw [mul_comm (O l j) (O k j)]
    _ = ∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ j : SpaceIndex,
        (O k j * O l j) • (P k * B * Q l) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [← Finset.sum_smul, orth]
      simpa only [mul_one, one_smul] using
        (delta_weight_sum k 1 (fun l => P k * B * Q l))

private theorem mixed_pair {O : Matrix SpaceIndex SpaceIndex ℝ}
    (hO : O * O.transpose = 1) (P Q : SpaceIndex → A) :
    orderedPair (mixedColumn O P) (mixedColumn O Q) = orderedPair P Q := by
  simpa only [orderedPair, mul_one] using mixed_pair_middle hO P Q (1 : A)

private theorem mixed_first_mul (O : Matrix SpaceIndex SpaceIndex ℝ)
    (B : A) (R : SpaceIndex → A) (j : SpaceIndex) :
    B * mixedColumn O R j = mixedColumn O (fun k => B * R k) j := by
  simp only [mixedColumn, Finset.mul_sum, Algebra.mul_smul_comm]

private theorem mixed_last_mul (O : Matrix SpaceIndex SpaceIndex ℝ)
    (P : SpaceIndex → A) (B : A) (j : SpaceIndex) :
    mixedColumn O P j * B = mixedColumn O (fun k => P k * B) j := by
  simp only [mixedColumn, Finset.sum_mul, Algebra.smul_mul_assoc]

private theorem mixed_middle_sum (O : Matrix SpaceIndex SpaceIndex ℝ)
    (P Q R : SpaceIndex → A) (j : SpaceIndex) :
    (∑ i : SpaceIndex, P i * mixedColumn O Q j * R i) =
      mixedColumn O (fun k => ∑ i : SpaceIndex, P i * Q k * R i) j := by
  calc
    _ = ∑ i : SpaceIndex, ∑ k : SpaceIndex, O k j • (P i * Q k * R i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [mixedColumn, Finset.mul_sum, Finset.sum_mul,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    _ = ∑ k : SpaceIndex, ∑ i : SpaceIndex, O k j • (P i * Q k * R i) := Finset.sum_comm
    _ = _ := by simp only [mixedColumn, Finset.smul_sum]

private theorem traceTriple_mix {O : Matrix SpaceIndex SpaceIndex ℝ}
    (hO : O * O.transpose = 1) (P Q R : SpaceIndex → A) (v w : SpaceIndex → ℝ)
    (hw : w = v ᵥ* O) :
    traceTriple (mixedColumn O P) (mixedColumn O Q) (mixedColumn O R) w =
      traceTriple P Q R v := by
  have hfirst :
      (∑ k : SpaceIndex, w k • (orderedPair (mixedColumn O P) (mixedColumn O Q) *
        mixedColumn O R k)) = ∑ k : SpaceIndex, v k • (orderedPair P Q * R k) := by
    rw [mixed_pair hO P Q]
    simp only [mixed_first_mul]
    exact mixed_vector hO v w (fun k => orderedPair P Q * R k) hw
  have hmiddle :
      (∑ j : SpaceIndex, w j • (∑ i : SpaceIndex, mixedColumn O P i *
        mixedColumn O Q j * mixedColumn O R i)) =
        ∑ j : SpaceIndex, v j • (∑ i : SpaceIndex, P i * Q j * R i) := by
    simp only [mixed_pair_middle hO P R, mixed_middle_sum]
    exact mixed_vector hO v w (fun j => ∑ i : SpaceIndex, P i * Q j * R i) hw
  have hlast :
      (∑ i : SpaceIndex, w i • (mixedColumn O P i *
        orderedPair (mixedColumn O Q) (mixedColumn O R))) =
        ∑ i : SpaceIndex, v i • (P i * orderedPair Q R) := by
    rw [mixed_pair hO Q R]
    simp only [mixed_last_mul]
    exact mixed_vector hO v w (fun i => P i * orderedPair Q R) hw
  simp only [traceTriple, hfirst, hmiddle, hlast]

private theorem traceTriple_map (C : A ≃ₐ[ℝ] A) (O : Matrix SpaceIndex SpaceIndex ℝ)
    (P Q R : SpaceIndex → A) (v : SpaceIndex → ℝ)
    (hP : ∀ j, C (P j) = mixedColumn O P j)
    (hQ : ∀ j, C (Q j) = mixedColumn O Q j)
    (hR : ∀ j, C (R j) = mixedColumn O R j) :
    C (traceTriple P Q R v) =
      traceTriple (mixedColumn O P) (mixedColumn O Q) (mixedColumn O R) v := by
  simp only [traceTriple, orderedPair, map_add, map_sum, map_smul, map_mul, hP, hQ, hR]

private theorem h3Contraction_trace (K : TrialColor → SpaceIndex → A) (x : TrialCoordinates) :
    h3Contraction K (orderedH3Tensor x) =
      ∑ a : TrialColor, ∑ b : TrialColor, ∑ c : TrialColor,
        traceTriple (K a) (K b) (K c) (h3ProjectedTrace x a b c) := by
  simp only [h3Contraction, literalTriple_trace]

/-- Spatial transport of the literal ordered H3 operator, without commuting factors. -/
theorem h3Operator_spatial_transport (C : A ≃ₐ[ℝ] A) (K : TrialColor → SpaceIndex → A)
    {O : Matrix SpaceIndex SpaceIndex ℝ} {x y : TrialCoordinates}
    (hO : O * O.transpose = 1) (hxy : SpatialCoordinates O x y)
    (hK : ∀ a j, C (K a j) = ∑ k, O k j • K a k) :
    C (h3Operator K y) = h3Operator K x := by
  rw [h3Operator, h3Operator, map_smul, h3Contraction_trace, h3Contraction_trace]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hv : h3ProjectedTrace y a b c = h3ProjectedTrace x a b c ᵥ* O := by
    funext k
    simpa only [Matrix.vecMul, dotProduct, mul_comm] using
      h3ProjectedTrace_spatial_transport hO hxy a b c k
  exact (traceTriple_map C O (K a) (K b) (K c) (h3ProjectedTrace y a b c)
    (hK a) (hK b) (hK c)).trans
      (traceTriple_mix hO (K a) (K b) (K c) (h3ProjectedTrace x a b c)
        (h3ProjectedTrace y a b c) hv)

#print axioms h3Operator_spatial_transport

theorem h3Family_spatial_transport (C : A ≃ₐ[ℝ] A) (K : TrialColor → SpaceIndex → A)
    {O : Matrix SpaceIndex SpaceIndex ℝ} {x y : TrialCoordinates}
    (hO : O * O.transpose = 1) (hxy : SpatialCoordinates O x y)
    (hK : ∀ a j, C (K a j) = ∑ k, O k j • K a k) (p : ℕ) :
    C (familyOperator K .H3 p y) = familyOperator K .H3 p x := by
  simp only [familyOperator, map_mul, map_pow, coreY_spatial_transport C K hO hxy hK,
    h3Operator_spatial_transport C K hO hxy hK]

#print axioms h3Family_spatial_transport

end
end FCP.BFSSFixed52
