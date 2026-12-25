import ColourNet

/-! LOCAL CANDIDATE, not qualified. Distance to the rank-one configurations, in space and colour together.

For `x ≠ 0` there are unit vectors `n ∈ ℝ⁹`, `q ∈ ℝ³` with `| x / |x| - n ⊗ q |² ≤ 36 V(x) / |x|⁴`. The colour direction is that of the largest row. No eigenvector is used, and nothing is claimed about how `n` and `q` vary with `x`. -/
set_option autoImplicit false

namespace FCP.RankOne
noncomputable section
open OAI.BFSSQuantum FCP.FrameField FCP.ValleyForm FCP.ColourNet FCP.ValleyChart

/-- Distance from a normalised vector to a unit vector, from the distance of a multiple. -/
theorem unit_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x v : E} {t : ℝ} (hv : ‖v‖ = 1) (ht : 0 < t) (h : ‖x - t • v‖ ^ 2 = ‖x‖ ^ 2 - t ^ 2) (hx : 0 < ‖x‖) :
    ‖‖x‖⁻¹ • x - v‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 - t ^ 2) / ‖x‖ ^ 2 := by
  have h1 : inner ℝ x v = t := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, abs_of_pos ht] at h
    have : t * (inner ℝ x v - t) = 0 := by nlinarith
    linarith [(mul_eq_zero.mp this).resolve_left ht.ne']
  have h2 : t ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x - t • v‖]
  have h3 : t ≤ ‖x‖ := le_of_sq_le_sq h2 (norm_nonneg _)
  have h4 : ‖‖x‖⁻¹ • x - v‖ ^ 2 = 2 * (‖x‖ - t) / ‖x‖ := by
    rw [norm_sub_sq_real, inner_smul_left, norm_smul, h1, hv, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']
    simp only [conj_trivial]; field_simp; ring
  rw [h4, div_le_div_iff₀ hx (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (mul_nonneg ht.le hx.le)]

theorem valley_norm (u : Fin 9 → ℝ) (n : Fin 3 → ℝ) (hu : ∑ i, u i ^ 2 = 1) (hn : ∑ b, n b ^ 2 = 1) : ‖valley 1 u n‖ = 1 := by
  have h : ‖valley 1 u n‖ ^ 2 = 1 := by
    rw [norm_rows]
    change ∑ j : Fin 9, ∑ b : Fin 3, (1 * u j * n b) ^ 2 = 1
    simp only [one_mul, mul_pow, ← Finset.mul_sum, hn, mul_one, hu]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem valley_smul (t : ℝ) (u : Fin 9 → ℝ) (n : Fin 3 → ℝ) : t • valley 1 u n = valley 1 (fun i => t * u i) n := by
  ext p; change t * (1 * u p.1 * n p.2) = 1 * (t * u p.1) * n p.2; ring

/-- The colour direction of a large row carries almost everything. -/
theorem exists_direction (x : Boson 2) (hx : x ≠ 0) : ∃ q : Fin 3 → ℝ, ∑ b, q b ^ 2 = 1 ∧ ‖x‖ ^ 2 * (‖x‖ ^ 2 - ‖along q x‖ ^ 2) ≤ 18 * V x ∧ 0 < ‖along q x‖ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let a : Fin 9 → ℝ := fun i => ∑ b, x (i, b) ^ 2
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ a ⟨0, Finset.mem_univ _⟩
  have h1 : ‖x‖ ^ 2 ≤ 9 * a i := by
    rw [norm_rows]
    calc ∑ j, a j ≤ ∑ _j : Fin 9, a i := Finset.sum_le_sum fun j hj => hi j hj
      _ = 9 * a i := by simp
  have hai : 0 < a i := by nlinarith [pow_pos hx0 2]
  let s : ℝ := Real.sqrt (a i)
  have hs : 0 < s := Real.sqrt_pos.mpr hai
  have hs2 : s ^ 2 = a i := Real.sq_sqrt hai.le
  let q : Fin 3 → ℝ := fun b => x (i, b) / s
  have hq : ∑ b, q b ^ 2 = 1 := by
    change ∑ b, (x (i, b) / s) ^ 2 = 1
    simp only [div_pow, ← Finset.sum_div, hs2]; exact div_self hai.ne'
  have h2 : ‖along (fun b => x (i, b)) x‖ ^ 2 = a i * ‖along q x‖ ^ 2 := by
    rw [along_sq, along_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ b, x (j, b) * q b = (∑ b, x (j, b) * x (i, b)) / s := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun b _ => by change x (j, b) * (x (i, b) / s) = _; ring
    rw [this, div_pow, hs2]; field_simp
  have h3 : ∀ k : Fin 9, ‖along (fun b => x (k, b)) x‖ ^ 2 ≤ a k * ‖x‖ ^ 2 := fun k => by
    have h4 := along_le (WithLp.toLp 2 fun b => x (k, b)) x
    have h5 : ‖(WithLp.toLp 2 fun b => x (k, b) : Col)‖ ^ 2 = a k := EuclideanSpace.real_norm_sq_eq _
    calc _ ≤ (‖(WithLp.toLp 2 fun b => x (k, b) : Col)‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      _ = _ := by rw [mul_pow, h5]
  have h6 : a i * (‖x‖ ^ 2 - ‖along q x‖ ^ 2) ≤ 2 * V x := by
    have h7 : ∑ k, a k = ‖x‖ ^ 2 := (norm_rows x).symm
    have h8 : a i * ‖x‖ ^ 2 - ‖along (fun b => x (i, b)) x‖ ^ 2 ≤ ∑ k, (a k * ‖x‖ ^ 2 - ‖along (fun b => x (k, b)) x‖ ^ 2) :=
      Finset.single_le_sum (f := fun k => a k * ‖x‖ ^ 2 - ‖along (fun b => x (k, b)) x‖ ^ 2) (fun k _ => sub_nonneg.mpr (h3 k)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h7, h2] at h8
    rw [V_rows]; nlinarith
  have h9 : 0 ≤ ‖x‖ ^ 2 - ‖along q x‖ ^ 2 := by
    have h4 := h3 i
    rw [h2] at h4; nlinarith [(mul_le_mul_iff_right₀ hai).mp h4]
  refine ⟨q, hq, by nlinarith, ?_⟩
  -- the row itself has component `s` along `q`
  have h10 : s ^ 2 ≤ ‖along q x‖ ^ 2 := by
    rw [along_sq]
    have h11 : ∑ b, x (i, b) * q b = s := by
      change ∑ b, x (i, b) * (x (i, b) / s) = s
      have : ∀ b, x (i, b) * (x (i, b) / s) = x (i, b) ^ 2 / s := fun b => by ring
      simp only [this, ← Finset.sum_div]
      change a i / s = s
      rw [← hs2]; field_simp
    calc s ^ 2 = (∑ b, x (i, b) * q b) ^ 2 := by rw [h11]
      _ ≤ _ := Finset.single_le_sum (f := fun j => (∑ b, x (j, b) * q b) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact lt_of_lt_of_le hs (le_of_sq_le_sq h10 (norm_nonneg _))

/-- **Explicit distance to rank one.** -/
theorem rank_one (x : Boson 2) (hx : x ≠ 0) : ∃ (n : Fin 9 → ℝ) (q : Fin 3 → ℝ), ∑ i, n i ^ 2 = 1 ∧ ∑ b, q b ^ 2 = 1 ∧ ‖‖x‖⁻¹ • x - valley 1 n q‖ ^ 2 ≤ 36 * V x / ‖x‖ ^ 4 := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨q, hq, h1, h2⟩ := exists_direction x hx
  set t := ‖along q x‖ with ht
  let n : Fin 9 → ℝ := fun i => (along q x) i / t
  have ht2 : ∑ i, (along q x) i ^ 2 = t ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
  have hn : ∑ i, n i ^ 2 = 1 := by
    change ∑ i, ((along q x) i / t) ^ 2 = 1
    simp only [div_pow, ← Finset.sum_div, ht2]; exact div_self (by positivity)
  have h3 : t • valley 1 n q = valley 1 (along q x) q := by
    rw [valley_smul]; congr 1; funext i; change t * ((along q x) i / t) = _; field_simp
  have h4 := unit_distance (valley_norm n q hn hq) h2 (by rw [h3, off_sq q hq]) hx0
  refine ⟨n, q, hn, hq, h4.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg hx0.le 2)]

#print axioms exists_direction
#print axioms rank_one
end
end FCP.RankOne
