import GroupedPairing

/-! LOCAL CANDIDATE, not qualified. **The real inequalities behind the rank-three angular Hardy estimate.** No physics, no integral, no square-root quadrature.

* `root_le`: for `σ, π > 0` and `t ≥ 0`, `t` is at most an explicit cubic in `t²`; the difference is `(t² − σt + π)² (t² + 2σt + σ² + π)/(2σ³π)`.
* `profile_le`: the sum of the three square roots of the projected coefficient table is at most `112 (α + β y + γ y² + δ y³)`, with rational coefficients.
* `rank_three`: for a `9 × 3` matrix of square sum `1`, with Gram matrix `Γ`, `γ (1 + 2 tr Γ²)/99 + δ (1 + 6 tr Γ² + 8 tr Γ³)/1287` is at most its value at `tr Γ² = 1/3`, `tr Γ³ = 1/9`.
* `average_lt`, `K_lt`: the resulting constant is less than `7/3`. -/
set_option autoImplicit false

namespace FCP.AngularScalar
noncomputable section
open Finset FCP.GroupedPairing

/-! ### Square roots. -/

/-- The cubic with parameters `σ, π`. -/
def cub (σ π L : ℝ) : ℝ := (L ^ 3 + (3 * π - 2 * σ ^ 2) * L ^ 2 + (σ ^ 4 - σ ^ 2 * π + 3 * π ^ 2) * L + π ^ 2 * (σ ^ 2 + π)) / (2 * σ ^ 3 * π)

theorem root_le {σ π : ℝ} (hσ : 0 < σ) (hπ : 0 < π) {L : ℝ} (hL : 0 ≤ L) : √L ≤ cub σ π L := by
  have h : √L ^ 2 = L := Real.sq_sqrt hL
  have ht := Real.sqrt_nonneg L
  have e : cub σ π L - √L = (√L ^ 2 - σ * √L + π) ^ 2 * (√L ^ 2 + 2 * σ * √L + σ ^ 2 + π) / (2 * σ ^ 3 * π) := by
    unfold cub
    have h0 : 2 * σ ^ 3 * π ≠ 0 := by positivity
    rw [div_sub' h0, div_left_inj' h0]
    generalize √L = t at h
    rw [← h]; ring
  have : 0 ≤ cub σ π L - √L := by rw [e]; positivity
  linarith

/-- The parameters for the three groups. -/
def cubic (y : ℝ) : ℝ := cub 101 2534 (2916 * (1 - y)) + cub 119 3529 (3904 - 2880 * y) + cub 12 32 (4 + 252 * y)

theorem profile_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : √(2916 * (1 - y)) + √(3904 - 2880 * y) + √(4 + 252 * y) ≤ cubic y :=
  add_le_add (add_le_add (root_le (by norm_num) (by norm_num) (by linarith)) (root_le (by norm_num) (by norm_num) (by linarith))) (root_le (by norm_num) (by norm_num) (by linarith))

/-- The coefficients of `cubic y / 112`. -/
def c0 : ℝ := cubic 0 / 112
def c2 : ℝ := (cubic 1 + cubic (-1) - 2 * cubic 0) / 224
def c3 : ℝ := (cubic 2 - 3 * cubic 1 + 3 * cubic 0 - cubic (-1)) / 672
def c1 : ℝ := (cubic 1 - cubic 0) / 112 - c2 - c3

theorem cubic_eq (y : ℝ) : cubic y / 112 = c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 := by
  unfold c1 c0 c2 c3 cubic cub; ring

theorem c3_pos : 0 < c3 := by unfold c3 cubic cub; norm_num
/-- The second-moment coefficient dominates the third. -/
theorem c_dom : 2 * c2 / 99 + c3 * (6 + 8 * (5 / 3)) / 1287 ≤ 0 := by unfold c2 c3 cubic cub; norm_num

/-- The bound of the averaged profile. -/
def cap : ℝ := c0 + c1 / 9 + c2 * (5 / 297) + c3 * (35 / 11583)

theorem cap_lt : cap < 10375 / 10000 := by unfold cap c1 c0 c2 c3 cubic cub; norm_num

/-! ### Rank three. -/

/-- `Σ_A (Σ_k K_Ak v_k)² ≤ ...`: the norm bound of a Gram matrix. -/
theorem gram_le {ι κ : Type*} [Fintype ι] [Fintype κ] (m : ι → κ → ℝ) (h : ∑ i, ∑ a, m i a ^ 2 = 1) (v : κ → ℝ) : ∑ i, (∑ a, m i a * v a) ^ 2 ≤ ∑ a, v a ^ 2 := by
  have : ∀ i, (∑ a, m i a * v a) ^ 2 ≤ (∑ a, m i a ^ 2) * ∑ a, v a ^ 2 := fun i => sum_mul_sq_le_sq_mul_sq _ _ _
  refine (sum_le_sum fun i _ => this i).trans_eq ?_
  rw [← sum_mul, h, one_mul]

/-- The cubic inequality for a symmetric matrix `K` on three labels of trace one with `K ≤ 1`: `tr K² ≥ 1/3`, `tr K³ − 1/9 ≤ (5/3)(tr K² − 1/3)`. -/
theorem three_labels (K : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, K a b = K b a) (ht : ∑ a, K a a = 1) (hK : ∀ v : Fin 3 → ℝ, ∑ a, ∑ b, v a * K a b * v b ≤ ∑ a, v a ^ 2) :
    1 / 3 ≤ ∑ a, ∑ b, K a b ^ 2 ∧ ∑ a, ∑ b, ∑ e, K a b * K b e * K e a - 1 / 9 ≤ 5 / 3 * (∑ a, ∑ b, K a b ^ 2 - 1 / 3) := by
  have s1 := hs 1 0; have s2 := hs 2 0; have s3 := hs 2 1
  have h1 := hK fun b => K 0 b - if b = 0 then 1 / 3 else 0
  have h2 := hK fun b => K 1 b - if b = 1 then 1 / 3 else 0
  have h3 := hK fun b => K 2 b - if b = 2 then 1 / 3 else 0
  simp only [Fin.sum_univ_three, Fin.isValue, reduceIte, show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 0) = False by decide, show ((1 : Fin 3) = 2) = False by decide,
    show ((2 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 1) = False by decide, s1, s2, s3] at h1 h2 h3 ht ⊢
  generalize K 0 0 = x at *; generalize K 1 1 = y at *; generalize K 0 1 = p at *; generalize K 0 2 = q at *; generalize K 1 2 = r at *
  obtain hz : K 2 2 = 1 - x - y := by linarith
  rw [hz] at h1 h2 h3 ⊢
  constructor
  · nlinarith [sq_nonneg (x - 1 / 3), sq_nonneg (y - 1 / 3), sq_nonneg (x + y - 2 / 3), sq_nonneg p, sq_nonneg q, sq_nonneg r]
  · nlinarith [h1, h2, h3]

/-- The Gram matrix of the rows. -/
def Gm {ι κ : Type*} [Fintype κ] (m : ι → κ → ℝ) (i j : ι) : ℝ := ∑ a, m i a * m j a

theorem gram_two {ι κ : Type*} [Fintype ι] [Fintype κ] (m : ι → κ → ℝ) : ∑ i, ∑ j, Gm m i j ^ 2 = ∑ a, ∑ b, Gm (fun a i => m i a) a b ^ 2 := by
  have e : ∀ i j, Gm m i j ^ 2 = ∑ a, ∑ b, m i a * m j a * (m i b * m j b) := fun i j => by rw [pow_two]; unfold Gm; rw [sum_mul_sum]
  have e' : ∀ a b, Gm (fun a i => m i a) a b ^ 2 = ∑ i, ∑ j, m i a * m j a * (m i b * m j b) := fun a b => by
    rw [pow_two]; unfold Gm; rw [sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [e, e']
  calc ∑ i, ∑ j, ∑ a, ∑ b, m i a * m j a * (m i b * m j b) = ∑ i, ∑ a, ∑ b, ∑ j, m i a * m j a * (m i b * m j b) :=
        sum_congr rfl fun i _ => by rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm

theorem gram_three {ι κ : Type*} [Fintype ι] [Fintype κ] (m : ι → κ → ℝ) :
    ∑ i, ∑ j, ∑ k, Gm m i j * Gm m j k * Gm m k i = ∑ a, ∑ b, ∑ e, Gm (fun a i => m i a) a b * Gm (fun a i => m i a) b e * Gm (fun a i => m i a) e a := by
  let A : Matrix ι κ ℝ := m
  have h1 : ∑ i, ∑ j, ∑ k, Gm m i j * Gm m j k * Gm m k i = ((A * A.transpose) * (A * A.transpose) * (A * A.transpose)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := A * A.transpose * (A * A.transpose)), Matrix.mul_apply (M := A * A.transpose) (N := A * A.transpose), sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; rfl
  have h2 : ∑ a, ∑ b, ∑ e, Gm (fun a i => m i a) a b * Gm (fun a i => m i a) b e * Gm (fun a i => m i a) e a = ((A.transpose * A) * (A.transpose * A) * (A.transpose * A)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := A.transpose * A * (A.transpose * A)), Matrix.mul_apply (M := A.transpose * A) (N := A.transpose * A), sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; rfl
  rw [h1, h2, show (A * A.transpose) * (A * A.transpose) * (A * A.transpose) = A * (A.transpose * A * (A.transpose * A) * A.transpose) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **The averaged second and third moments** of a `ι × 3` matrix of square sum one. -/
theorem rank_three {ι : Type*} [Fintype ι] (m : ι → Fin 3 → ℝ) (h : ∑ i, ∑ a, m i a ^ 2 = 1) :
    c2 * ((1 + 2 * ∑ i, ∑ j, Gm m i j ^ 2) / 99) + c3 * ((1 + 6 * ∑ i, ∑ j, Gm m i j ^ 2 + 8 * ∑ i, ∑ j, ∑ k, Gm m i j * Gm m j k * Gm m k i) / 1287) ≤ c2 * (5 / 297) + c3 * (35 / 11583) := by
  have hq : ∀ v : Fin 3 → ℝ, ∑ a, ∑ b, v a * Gm (fun a i => m i a) a b * v b = ∑ i, (∑ a, m i a * v a) ^ 2 := fun v => by
    have e : ∀ i, (∑ a, m i a * v a) ^ 2 = ∑ a, ∑ b, m i a * v a * (m i b * v b) := fun i => by rw [pow_two, sum_mul_sum]
    simp_rw [e]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    unfold Gm; rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
  have k1 : ∀ a b, Gm (fun a i => m i a) a b = Gm (fun a i => m i a) b a := fun a b => by unfold Gm; exact sum_congr rfl fun i _ => mul_comm _ _
  have k2 : ∑ a, Gm (fun a i => m i a) a a = 1 := by
    have k3 : ∑ a, ∑ i, m i a ^ 2 = 1 := (sum_comm (f := fun a i => m i a ^ 2)).trans h
    exact (sum_congr rfl fun a _ => sum_congr rfl fun i _ => (pow_two _).symm).trans k3
  obtain ⟨h2, h3⟩ := three_labels (Gm fun a i => m i a) k1 k2 fun v => by rw [hq]; exact gram_le m h v
  rw [gram_two, gram_three]
  have p := c3_pos
  have k := c_dom
  generalize ∑ a, ∑ b, Gm (fun a i => m i a) a b ^ 2 = s at *
  generalize ∑ a, ∑ b, ∑ e, Gm (fun a i => m i a) a b * Gm (fun a i => m i a) b e * Gm (fun a i => m i a) e a = r at *
  nlinarith [mul_le_mul_of_nonneg_left h3 p.le, mul_nonneg (sub_nonneg.mpr h2) (neg_nonneg.mpr k)]

/-! ### The constant. -/

/-- The constant of the angular estimate. -/
def K : ℝ := (2 * S / (2 - cap)) ^ 2

theorem S_lt' : S < 183777 / 250000 := by
  have h : √(1 / 7 : ℝ) < 183777 / 250000 - 5 / 14 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold S; linarith

theorem K_nonneg : 0 ≤ K := sq_nonneg _

/-- **The rational bound.** -/
theorem K_lt : K < 7 / 3 := by
  have h0 : 9625 / 10000 < 2 - cap := by linarith [cap_lt]
  have h1 : 2 * S / (2 - cap) < 2 * (183777 / 250000) / (9625 / 10000) := div_lt_div₀ (by linarith [S_lt']) h0.le (by norm_num) (by norm_num)
  have h2 : 0 ≤ 2 * S / (2 - cap) := div_nonneg (by linarith [S_pos]) (by linarith)
  unfold K
  calc (2 * S / (2 - cap)) ^ 2 < (2 * (183777 / 250000) / (9625 / 10000)) ^ 2 := pow_lt_pow_left₀ h1 h2 (by norm_num)
    _ < 7 / 3 := by norm_num

/-- `2a ≤ 2S√(ea) + c a` gives `a ≤ K e`. -/
theorem absorb' {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (h : 2 * a ≤ 2 * S * √(e * a) + cap * a) : a ≤ K * e := by
  have h0 : 0 < 2 - cap := by linarith [cap_lt]
  rcases ha.eq_or_lt with rfl | ha'
  · exact mul_nonneg K_nonneg he
  have h1 : a ≤ 2 * S / (2 - cap) * √(e * a) := by rw [div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
  have h2 := pow_le_pow_left₀ ha h1 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg he ha)] at h2
  exact le_of_mul_le_mul_right (by calc a * a = a ^ 2 := by ring
    _ ≤ K * (e * a) := h2
    _ = K * e * a := by ring) ha'

#print axioms profile_le
#print axioms rank_three
#print axioms cap_lt
#print axioms K_lt
#print axioms absorb'
end
end FCP.AngularScalar
