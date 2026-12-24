import ValleyForm

/-! LOCAL CANDIDATE, not qualified. Colour cones and the region outside all of them (geometry only, no operators).

`x ∈ ℝ^{9×3}`, `along n x = x n ∈ ℝ⁹`. The potential is `V(x) = ½ (|x|⁴ - Σ_i |x x_i|²)` with `x_i ∈ ℝ³` the rows. If `|x n|² ≤ r |x|²` for every unit
colour vector `n`, then `V(x) ≥ (1 - r)/2 |x|⁴`. It is enough to know this at the points of a finite net of the sphere, with a smaller constant. -/
set_option autoImplicit false

namespace FCP.ColourNet
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.FrameField FCP.ValleyForm

/-- Colour space. -/
abbrev Col := EuclideanSpace ℝ (Fin 3)

theorem along_sq (n : Fin 3 → ℝ) (x : Boson 2) : ‖along n x‖ ^ 2 = ∑ j : Fin 9, (∑ b, x (j, b) * n b) ^ 2 := EuclideanSpace.real_norm_sq_eq _

theorem norm_rows (x : Boson 2) : ‖x‖ ^ 2 = ∑ j : Fin 9, ∑ b : Fin 3, x (j, b) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; rfl

theorem along_neg (n : Fin 3 → ℝ) (x : Boson 2) : ‖along (-n) x‖ = ‖along n x‖ := by
  have h : ‖along (-n) x‖ ^ 2 = ‖along n x‖ ^ 2 := by simp only [along_sq, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem along_sub (n m : Fin 3 → ℝ) (x : Boson 2) : along (n - m) x = along n x - along m x := by
  apply PiLp.ext; intro j
  change ∑ b, x (j, b) * (n b - m b) = ∑ b, x (j, b) * n b - ∑ b, x (j, b) * m b
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem along_le (n : Col) (x : Boson 2) : ‖along n x‖ ≤ ‖n‖ * ‖x‖ := by
  have h : ‖along n x‖ ^ 2 ≤ (‖n‖ * ‖x‖) ^ 2 := by
    rw [along_sq, mul_pow, norm_rows, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h

/-- Lagrange's identity, summed over pairs of rows. -/
theorem wedge_rows (X : Fin 9 → Fin 3 → ℝ) : ∑ i, ∑ j, FCP.BFSSSU2.colorWedgeSquared (X i) (X j) =
    (∑ i, ∑ b, X i b ^ 2) * (∑ i, ∑ b, X i b ^ 2) - ∑ i, ∑ j, (∑ b, X j b * X i b) ^ 2 := by
  have e : ∀ i j, FCP.BFSSSU2.colorWedgeSquared (X i) (X j) = (∑ b, X i b ^ 2) * (∑ b, X j b ^ 2) - (∑ b, X j b * X i b) ^ 2 := fun i j => by
    simp only [FCP.BFSSSU2.colorWedgeSquared, Fin.sum_univ_three]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The potential through the rows. -/
theorem V_rows (x : Boson 2) : V x = 1 / 2 * (‖x‖ ^ 4 - ∑ i : Fin 9, ‖along (fun b => x (i, b)) x‖ ^ 2) := by
  let X : Fin 9 → Fin 3 → ℝ := fun i b => x (i, b)
  have h : V x = 1 / 2 * ∑ i, ∑ j, FCP.BFSSSU2.colorWedgeSquared (X i) (X j) := by
    change FCP.BFSSSU2GaugeG1A.pairedAlgebraData.deformedBosonicPotential 1 0 x = _
    rw [FCP.BFSSSU2.deformedBosonicPotential_one_zero_eq_wedge FCP.BFSSSU2GaugeG1A.pairedAlgebraData
      (fun a => FCP.BFSSSU2Full.concreteAlgebraData_color a) x]
    exact FCP.RotationalSourceBinding.sum_pairs (fun i j => FCP.BFSSSU2.colorWedgeSquared (X i) (X j))
      (fun i j => by simp only [FCP.BFSSSU2.colorWedgeSquared]; ring) (fun i => by simp only [FCP.BFSSSU2.colorWedgeSquared]; ring)
  have h2 : ‖x‖ ^ 2 = ∑ i, ∑ b, X i b ^ 2 := norm_rows x
  have h3 : ∀ i, ‖along (fun b => x (i, b)) x‖ ^ 2 = ∑ j, (∑ b, X j b * X i b) ^ 2 := fun i => along_sq _ x
  rw [h, wedge_rows, ← h2, Finset.sum_congr rfl fun i _ => h3 i]; ring

theorem V_nonneg (x : Boson 2) : 0 ≤ V x := by
  have h : ∑ i : Fin 9, ‖along (fun b => x (i, b)) x‖ ^ 2 ≤ ‖x‖ ^ 4 := by
    have e : ‖x‖ ^ 4 = ∑ i : Fin 9, (∑ b : Fin 3, x (i, b) ^ 2) * ‖x‖ ^ 2 := by rw [← Finset.sum_mul, ← norm_rows]; ring
    rw [e]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := along_le (WithLp.toLp 2 fun b => x (i, b)) x
    have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
    have h3 : ‖(WithLp.toLp 2 fun b => x (i, b) : Col)‖ ^ 2 = ∑ b : Fin 3, x (i, b) ^ 2 := EuclideanSpace.real_norm_sq_eq _
    rwa [mul_pow, h3] at h2
  rw [V_rows]; linarith

/-- **Away from the valley the potential is quartic.** -/
theorem V_ge {r : ℝ} (x : Boson 2) (h : ∀ n : Col, ‖n‖ = 1 → ‖along n x‖ ^ 2 ≤ r * ‖x‖ ^ 2) : (1 - r) / 2 * ‖x‖ ^ 4 ≤ V x := by
  have h1 : ∀ n : Col, ‖along n x‖ ^ 2 ≤ ‖n‖ ^ 2 * (r * ‖x‖ ^ 2) := fun n => by
    by_cases h0 : n = 0
    · have := along_le n x
      rw [h0, norm_zero, zero_mul] at this
      rw [h0, le_antisymm this (norm_nonneg _)]; simp
    · have hp : 0 < ‖n‖ := norm_pos_iff.mpr h0
      have h2 := h (‖n‖⁻¹ • n) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne'])
      have h3 : ‖along (‖n‖⁻¹ • n : Col) x‖ ^ 2 = (‖n‖⁻¹) ^ 2 * ‖along n x‖ ^ 2 := by
        simp only [along_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_pow, Finset.mul_sum]
        exact congrArg (· ^ 2) (Finset.sum_congr rfl fun b _ => by rw [PiLp.smul_apply, smul_eq_mul]; ring)
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖n‖)
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp.ne', one_pow, one_mul] at h4
  have h2 : ∑ i : Fin 9, ‖along (fun b => x (i, b)) x‖ ^ 2 ≤ r * ‖x‖ ^ 4 := by
    have e : r * ‖x‖ ^ 4 = ∑ i : Fin 9, (∑ b : Fin 3, x (i, b) ^ 2) * (r * ‖x‖ ^ 2) := by rw [← Finset.sum_mul, ← norm_rows]; ring
    rw [e]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 := h1 (WithLp.toLp 2 fun b => x (i, b))
    have h3 : ‖(WithLp.toLp 2 fun b => x (i, b) : Col)‖ ^ 2 = ∑ b : Fin 3, x (i, b) ^ 2 := EuclideanSpace.real_norm_sq_eq _
    rwa [h3] at h2
  rw [V_rows]; linarith

/-- From a net to all unit vectors. -/
theorem V_ge_net {ι : Type*} (e : ι → Col) {δ κ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (hnet : ∀ n : Col, ‖n‖ = 1 → ∃ j, ‖n - e j‖ ≤ δ) (x : Boson 2)
    (h : ∀ j, ‖along (e j) x‖ ≤ κ * ‖x‖) : (1 - (κ + δ) ^ 2) / 2 * ‖x‖ ^ 4 ≤ V x := by
  refine V_ge x fun n hn => ?_
  obtain ⟨j, hj⟩ := hnet n hn
  have h1 : ‖along n x‖ ≤ (κ + δ) * ‖x‖ := by
    have e1 : along n x = along (e j) x + along (n - e j : Col) x := by
      have := along_sub n (e j) x
      rw [show along (n - e j : Col) x = along n x - along (e j) x from this, add_sub_cancel]
    have h2 := (along_le (n - e j) x).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg x))
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    linarith [h j]
  have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
  rwa [mul_pow] at h2

/-- The sphere has finite nets. -/
theorem exists_net {δ : ℝ} (hδ : 0 < δ) : ∃ (m : ℕ) (e : Fin m → Col), (∀ j, ‖e j‖ = 1) ∧ ∀ n : Col, ‖n‖ = 1 → ∃ j, ‖n - e j‖ ≤ δ := by
  obtain ⟨t, ht, hf, hc⟩ := (isCompact_sphere (0 : Col) 1).elim_finite_subcover_image (b := Metric.sphere (0 : Col) 1) (c := fun y => Metric.ball y δ)
    (fun _ _ => Metric.isOpen_ball) (fun y hy => Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self hδ⟩)
  have := hf.fintype
  let q := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun j => (q j : Col), fun j => mem_sphere_zero_iff_norm.mp (ht (q j).2), fun n hn => ?_⟩
  obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.mp (hc (mem_sphere_zero_iff_norm.mpr hn))
  refine ⟨q.symm ⟨y, hy⟩, ?_⟩
  change ‖n - (q (q.symm ⟨y, hy⟩) : Col)‖ ≤ δ
  rw [Equiv.apply_symm_apply, ← dist_eq_norm]
  exact le_of_lt h

/-- A rotation whose first row is a given unit vector, up to sign. -/
theorem exists_rotation (e : Col) (he : ‖e‖ = 1) : ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * R.transpose = 1 ∧ R.det = 1 ∧ (R 0 = e ∨ R 0 = -e) := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := Col) (ι := Fin 3) (by simp) (v := fun _ => e) (s := {0})
    ⟨fun _ => he, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  let Q : Matrix (Fin 3) (Fin 3) ℝ := fun a c => b a c
  have hQ : Q * Q.transpose = 1 := by
    ext a c
    have h := orthonormal_iff_ite.mp b.orthonormal a c
    rw [PiLp.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h0 : Q 0 = e := by
    have := hb 0 rfl
    funext c; exact congrArg (fun v : Col => v c) this
  have hd : Q.det * Q.det = 1 := by
    have h := congrArg Matrix.det hQ
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rcases mul_self_eq_one_iff.mp hd with h | h
  · exact ⟨Q, hQ, h, Or.inl h0⟩
  · refine ⟨-Q, by rw [Matrix.transpose_neg, neg_mul_neg, hQ], ?_, Or.inr ?_⟩
    · rw [Matrix.det_neg, h]; norm_num
    · funext c; change -(Q 0 c) = _; rw [h0]; rfl

/-- The part of `x` off the direction `n`. -/
theorem off_sq (n : Fin 3 → ℝ) (hn : ∑ b, n b ^ 2 = 1) (x : Boson 2) : ‖x - valley 1 (along n x) n‖ ^ 2 = ‖x‖ ^ 2 - ‖along n x‖ ^ 2 := by
  have h : ∀ X : Fin 3 → ℝ, ∑ b, (X b - (∑ c, X c * n c) * n b) ^ 2 = ∑ b, X b ^ 2 - (∑ c, X c * n c) ^ 2 := fun X => by
    have e2 : ∑ b, 2 * X b * ((∑ c, X c * n c) * n b) = 2 * (∑ c, X c * n c) ^ 2 := by
      rw [sq, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hn, e2]; ring
  rw [norm_rows, norm_rows, along_sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (h fun b => x (j, b))
  change (x (j, b) - 1 * (∑ c, x (j, c) * n c) * n b) ^ 2 = _
  rw [one_mul]; rfl

/-- `|x n|² ≥ |x|²/(1 + η²)` is the cone `|y| ≤ η |u|`. -/
theorem cone_of_ge (n : Fin 3 → ℝ) (hn : ∑ b, n b ^ 2 = 1) {η : ℝ} (hη : 0 ≤ η) (x : Boson 2) (h : ‖x‖ ^ 2 ≤ (1 + η ^ 2) * ‖along n x‖ ^ 2) :
    ‖x - valley 1 (along n x) n‖ ≤ η * ‖along n x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [off_sq n hn, mul_pow]; linarith

#print axioms V_ge_net
#print axioms exists_net
#print axioms exists_rotation
#print axioms cone_of_ge
end
end FCP.ColourNet
