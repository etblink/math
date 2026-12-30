import Mathlib

/-! LOCAL CANDIDATE, not qualified. Quadratic elements of a CAR algebra.

`A` is any complex algebra and `θ : I → A` satisfies `θᵢθⱼ + θⱼθᵢ = δᵢⱼ`. For a complex matrix `M` put
`D θ M = Σ Mᵢⱼ θᵢθⱼ`.

* `bracket`: `[D M, D N] = 2 D [M, N]` for skew `M`, `N`;
* `two_D`: `2 D F = D (F - Fᵀ) + tr F` for every `F`;
* `quartic`: if `W` is skew in the first pair, symmetric under exchange of the pairs, and its cyclic sum
  over the first three indices vanishes, then `Σ W θθθθ = ½ Σ Wᵢⱼⱼᵢ`, a scalar.

`quartic` replaces the comparison of alternating parts on all index quadruples. -/

set_option linter.unusedSectionVars false

namespace FCP.CarBilinear
open Finset Matrix

variable {I A : Type*} [Fintype I] [DecidableEq I] [Ring A] [Algebra ℂ A]

/-- `Σ Mᵢⱼ θᵢ θⱼ`. -/
def D (θ : I → A) (M : Matrix I I ℂ) : A := ∑ i, ∑ j, M i j • (θ i * θ j)

/-- `Σ Wᵢⱼₖₗ θᵢ θⱼ θₖ θₗ`. -/
def Q (θ : I → A) (W : I → I → I → I → ℂ) : A := ∑ i, ∑ j, ∑ k, ∑ l, W i j k l • (θ i * θ j * (θ k * θ l))

section Linear
variable (θ : I → A)

theorem D_add (M N : Matrix I I ℂ) : D θ (M + N) = D θ M + D θ N := by
  simp only [D, Matrix.add_apply, add_smul, sum_add_distrib]
theorem D_smul (c : ℂ) (M : Matrix I I ℂ) : D θ (c • M) = c • D θ M := by
  simp only [D, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sum]
theorem D_zero : D θ (0 : Matrix I I ℂ) = 0 := by simp [D]
theorem D_neg (M : Matrix I I ℂ) : D θ (-M) = -D θ M := by simp [D]
theorem D_sub (M N : Matrix I I ℂ) : D θ (M - N) = D θ M - D θ N := by
  rw [sub_eq_add_neg, D_add, D_neg, sub_eq_add_neg]
theorem D_sum {κ : Type*} (t : Finset κ) (M : κ → Matrix I I ℂ) : D θ (∑ p ∈ t, M p) = ∑ p ∈ t, D θ (M p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [D]
  | insert a t h ih => rw [sum_insert h, sum_insert h, D_add, ih]

/-- Products of quadratic elements are quartic elements. -/
theorem D_mul (M N : Matrix I I ℂ) : D θ M * D θ N = Q θ fun i j k l => M i j * N k l := by
  unfold D Q
  rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]; refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun l _ => ?_
  rw [smul_mul_smul_comm]

theorem Q_add (W W' : I → I → I → I → ℂ) : (Q θ fun i j k l => W i j k l + W' i j k l) = Q θ W + Q θ W' := by
  simp only [Q, add_smul, sum_add_distrib]
theorem Q_smul (c : ℂ) (W : I → I → I → I → ℂ) : (Q θ fun i j k l => c * W i j k l) = c • Q θ W := by
  simp only [Q, mul_smul, smul_sum]
theorem Q_sum {κ : Type*} (t : Finset κ) (W : κ → I → I → I → I → ℂ) :
    (Q θ fun i j k l => ∑ p ∈ t, W p i j k l) = ∑ p ∈ t, Q θ (W p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Q]
  | insert a t h ih => simp only [sum_insert h]; rw [Q_add, ih]

end Linear

variable {θ : I → A} (car : ∀ i j, θ i * θ j + θ j * θ i = if i = j then 1 else 0)
include car

theorem swap (i j : I) : θ i * θ j = (if i = j then 1 else 0) - θ j * θ i := by rw [← car i j]; abel

/-- `θₖ` through a pair. -/
theorem pair_theta (i j k : I) : θ i * θ j * θ k = θ k * (θ i * θ j) + ((if j = k then θ i else 0) - (if i = k then θ j else 0)) := by
  have h1 := swap car j k
  have h2 := swap car i k
  have e1 : θ i * θ j * θ k = θ i * (θ j * θ k) := mul_assoc _ _ _
  have e2 : θ i * (θ k * θ j) = (θ i * θ k) * θ j := (mul_assoc _ _ _).symm
  rw [e1, h1, mul_sub, e2, h2, sub_mul, mul_assoc]
  split_ifs <;> simp <;> abel

/-- `[D M, θₖ] = 2 Σᵢ Mᵢₖ θᵢ` for skew `M`. -/
theorem comm_theta {M : Matrix I I ℂ} (hM : Mᵀ = -M) (k : I) :
    D θ M * θ k = θ k * D θ M + (2 : ℂ) • ∑ i, M i k • θ i := by
  have sk (i j : I) : M i j = -M j i := by
    have := congrFun (congrFun hM j) i
    simpa using this
  have h1 : D θ M * θ k = θ k * D θ M + ∑ i, ∑ j, M i j • ((if j = k then θ i else 0) - (if i = k then θ j else 0)) := by
    unfold D
    rw [sum_mul, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [sum_mul, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, pair_theta car, smul_add, mul_smul_comm]
  have a1 : ∑ i, ∑ j, M i j • (if j = k then θ i else 0) = ∑ i, M i k • θ i := by simp
  have a2 : ∑ i, ∑ j, M i j • (if i = k then θ j else 0) = -∑ i, M i k • θ i := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [sk k j, neg_smul]
  rw [h1]
  simp only [smul_sub, sum_sub_distrib]
  rw [a1, a2, two_smul, sub_neg_eq_add]

/-- **The CAR bilinears close**: `[D M, D N] = 2 D [M, N]` for skew matrices. -/
theorem bracket {M N : Matrix I I ℂ} (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    D θ M * D θ N - D θ N * D θ M = (2 : ℂ) • D θ (M * N - N * M) := by
  have skN (i j : I) : N i j = -N j i := by
    have := congrFun (congrFun hN j) i
    simpa using this
  have skM (i j : I) : M i j = -M j i := by
    have := congrFun (congrFun hM j) i
    simpa using this
  have h (k l : I) : D θ M * (θ k * θ l) = θ k * θ l * D θ M + (2 : ℂ) • (∑ i, M i l • (θ k * θ i) + ∑ i, M i k • (θ i * θ l)) := by
    rw [← mul_assoc, comm_theta car hM, add_mul, mul_assoc, comm_theta car hM l, mul_add, ← mul_assoc, add_assoc, smul_add]
    congr 1
    rw [mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
    simp only [mul_smul_comm, smul_mul_assoc]
  have h2 : D θ M * D θ N = D θ N * D θ M + (2 : ℂ) • ∑ k, ∑ l, N k l • (∑ i, M i l • (θ k * θ i) + ∑ i, M i k • (θ i * θ l)) := by
    conv_lhs => rw [show D θ N = ∑ k, ∑ l, N k l • (θ k * θ l) from rfl]
    conv_rhs => rw [show D θ N = ∑ k, ∑ l, N k l • (θ k * θ l) from rfl]
    rw [mul_sum, sum_mul, smul_sum, ← sum_add_distrib]; refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, sum_mul, smul_sum, ← sum_add_distrib]; refine sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, h, smul_add, smul_mul_assoc, smul_comm (N k l)]
  have b1 : ∑ k, ∑ l, N k l • ∑ i, M i l • (θ k * θ i) = -D θ (N * M) := by
    unfold D
    rw [← sum_neg_distrib]; refine sum_congr rfl fun k _ => ?_
    simp only [smul_sum, smul_smul]
    rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [← sum_smul, ← neg_smul, Matrix.mul_apply, ← sum_neg_distrib]
    congr 1; refine sum_congr rfl fun l _ => ?_
    rw [skM i l]; ring
  have b2 : ∑ k, ∑ l, N k l • ∑ i, M i k • (θ i * θ l) = D θ (M * N) := by
    unfold D
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    simp_rw [sum_comm (s := univ) (t := univ) (f := fun x i => (N x _ * M i x) • (θ i * θ _))]
    rw [sum_comm]; refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    rw [← sum_smul, Matrix.mul_apply]
    congr 1; exact sum_congr rfl fun k _ => mul_comm _ _
  rw [h2, add_sub_cancel_left]
  simp only [smul_add, sum_add_distrib]
  rw [b1, b2, D_sub, smul_sub, smul_neg]; abel

/-- `2 D F = D (F - Fᵀ) + tr F`, for every matrix. -/
theorem two_D (F : Matrix I I ℂ) : (2 : ℂ) • D θ F = D θ (F - Fᵀ) + F.trace • (1 : A) := by
  have h : D θ F = F.trace • (1 : A) - D θ Fᵀ := by
    have e : D θ Fᵀ = ∑ i, ∑ j, F i j • (θ j * θ i) := by unfold D; rw [sum_comm]; rfl
    rw [e]; unfold D Matrix.trace
    rw [sum_smul, ← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
    have : (F.diag i) • (1 : A) = ∑ j, F i j • (if i = j then (1 : A) else 0) := by simp
    rw [this, ← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
    rw [swap car i j, smul_sub]
  rw [D_sub, two_smul]; nth_rewrite 2 [h]; abel

/-- **Quartic elements with vanishing cyclic part are scalars.** -/
theorem quartic {W : I → I → I → I → ℂ} (sk : ∀ i j k l, W i j k l = -W j i k l) (pr : ∀ i j k l, W i j k l = W k l i j)
    (cyc : ∀ i j k l, W i j k l + W j k i l + W k i j l = 0) :
    Q θ W = ((∑ i, ∑ j, W i j j i) / 2) • (1 : A) := by
  -- the cubic step, for a fixed last index
  have cubic (l : I) : ∑ i, ∑ j, ∑ k, W i j k l • (θ i * θ j * θ k) = ∑ i, (∑ j, W i j j l) • θ i := by
    set S := ∑ i, ∑ j, ∑ k, W i j k l • (θ i * θ j * θ k) with hS
    have r1 : ∑ i, ∑ j, ∑ k, W j k i l • (θ i * θ j * θ k) = ∑ i, ∑ j, ∑ k, W i j k l • (θ k * θ i * θ j) := by
      rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
    have r2 : ∑ i, ∑ j, ∑ k, W k i j l • (θ i * θ j * θ k) = ∑ i, ∑ j, ∑ k, W i j k l • (θ j * θ k * θ i) := by
      have : ∀ f : I → I → I → A, ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := fun f => by
        rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
        have : ∑ i, ∑ j, ∑ k, f i j k = ∑ i, ∑ k, ∑ j, f i j k := sum_congr rfl fun i _ => sum_comm
        rw [sum_comm, this, sum_comm]
      rw [this]
    have z : S + ∑ i, ∑ j, ∑ k, W j k i l • (θ i * θ j * θ k) + ∑ i, ∑ j, ∑ k, W k i j l • (θ i * θ j * θ k) = 0 := by
      rw [hS]; simp only [← sum_add_distrib, ← add_smul, cyc, zero_smul, sum_const_zero]
    set R := ∑ i, (∑ j, W i j j l) • θ i with hR
    have p1 : ∑ i, ∑ j, ∑ k, W i j k l • (if j = k then θ i else 0) = R := by
      rw [hR]; refine sum_congr rfl fun i _ => ?_
      rw [sum_smul]; refine sum_congr rfl fun j _ => ?_
      simp
    have p2 : ∑ i, ∑ j, ∑ k, W i j k l • (if i = k then θ j else 0) = -R := by
      rw [sum_comm, hR, ← sum_neg_distrib]; refine sum_congr rfl fun j _ => ?_
      rw [← neg_smul, ← sum_neg_distrib, sum_smul]; refine sum_congr rfl fun i _ => ?_
      simp only [smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true]
      rw [sk i j]
    have p3 : ∑ i, ∑ j, ∑ k, W i j k l • (if i = j then θ k else 0) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [sum_comm]; refine sum_eq_zero fun k _ => ?_
      have : W i i k l = 0 := by have := sk i i k l; exact self_eq_neg.mp this
      simp [this]
    have q1 : ∑ i, ∑ j, ∑ k, W i j k l • (θ k * θ i * θ j) = S - (R + R) := by
      have e (i j k : I) : W i j k l • (θ k * θ i * θ j) = W i j k l • (θ i * θ j * θ k) - (W i j k l • (if j = k then θ i else 0) - W i j k l • (if i = k then θ j else 0)) := by
        rw [pair_theta car i j k, smul_add, smul_sub, mul_assoc]; abel
      simp only [e, sum_sub_distrib]; rw [p1, p2, sub_neg_eq_add]
    have q2 : ∑ i, ∑ j, ∑ k, W i j k l • (θ j * θ k * θ i) = S - R := by
      have e (i j k : I) : W i j k l • (θ j * θ k * θ i) = W i j k l • (θ i * θ j * θ k) + (W i j k l • (if i = k then θ j else 0) - W i j k l • (if i = j then θ k else 0)) := by
        rw [mul_assoc, swap car k i, mul_sub, ← mul_assoc, swap car j i, sub_mul]
        simp only [eq_comm (a := k), eq_comm (a := j) (b := i)]
        split_ifs <;> simp [smul_sub] <;> abel
      simp only [e, sum_add_distrib, sum_sub_distrib]; rw [p2, p3]; abel
    rw [r1, r2, q1, q2] at z
    have z' : (3 : ℂ) • S = (3 : ℂ) • R := by
      have : (3 : ℂ) • S - (3 : ℂ) • R = S + (S - (R + R)) + (S - R) := by module
      rw [z] at this; exact sub_eq_zero.mp this
    exact smul_right_injective A (by norm_num : (3 : ℂ) ≠ 0) z'
  have h1 : Q θ W = ∑ l, ∑ i, (∑ j, W i j j l) • (θ i * θ l) := by
    have : Q θ W = ∑ l, (∑ i, ∑ j, ∑ k, W i j k l • (θ i * θ j * θ k)) * θ l := by
      unfold Q
      have : ∀ f : I → I → I → I → A, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l := fun f => by
        have a : ∀ i j, ∑ k, ∑ l, f i j k l = ∑ l, ∑ k, f i j k l := fun i j => sum_comm
        have b : ∀ i, ∑ j, ∑ l, ∑ k, f i j k l = ∑ l, ∑ j, ∑ k, f i j k l := fun i => sum_comm
        simp only [a, b]; exact sum_comm
      rw [this]; refine sum_congr rfl fun l _ => ?_
      simp only [sum_mul, smul_mul_assoc, mul_assoc]
    rw [this]; refine sum_congr rfl fun l _ => ?_
    rw [cubic, sum_mul]; simp only [smul_mul_assoc]
  -- the contraction is symmetric
  have sym (i l : I) : ∑ j, W i j j l = ∑ j, W l j j i := by
    refine sum_congr rfl fun j _ => ?_
    rw [pr i j j l, sk j l i j, pr l j i j, sk i j l j, neg_neg, pr l j j i, sk j i l j]
  have h2 : Q θ W = D θ (Matrix.of fun i l => ∑ j, W i j j l) := by
    rw [h1, sum_comm]; rfl
  have h3 := two_D car (Matrix.of fun i l => ∑ j, W i j j l)
  have h4 : (Matrix.of fun i l => ∑ j, W i j j l) - (Matrix.of fun i l => ∑ j, W i j j l)ᵀ = 0 := by
    ext i l; simp [sym i l]
  rw [h4, D_zero, zero_add, ← h2] at h3
  have h5 := congrArg (fun a => (1 / 2 : ℂ) • a) h3
  simp only [smul_smul] at h5
  norm_num at h5
  rw [h5]; congr 1
  rw [Matrix.trace]; simp only [Matrix.diag, Matrix.of_apply]; ring

#print axioms bracket
#print axioms two_D
#print axioms quartic

end FCP.CarBilinear
