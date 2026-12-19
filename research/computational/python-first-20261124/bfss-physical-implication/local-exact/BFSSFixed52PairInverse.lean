import BFSSFixed52HaffPowerSum

/-! FIXED52 O9 step 1 (owner option B): invariants and contractions of the inverse paired
precision matrix, as rational functions of `t = n·m`.

For unit vectors `u, v`, `K = γ I − h u uᵀ − k v vᵀ`, `t = u ⬝ v` and
`Δ = (γ − h)(γ − k) − h k t²`:

* `pm_det`: `det K = γ Δ`; `pm_trace`: `tr K = 3γ − h − k`; `pm_e2`: `e₂ K = γ(2γ − h − k) + Δ`;
* `inv_trace`, `inv_e2`, `inv_det`: for any invertible real 3 × 3 matrix,
  `tr A⁻¹ = e₂ A / det A`, `e₂ A⁻¹ = tr A / det A`, `det A⁻¹ = (det A)⁻¹`;
* `inv_u`, `inv_v`: `K⁻¹ u = Δ⁻¹((γ − k) u + k t v)`, `K⁻¹ v = Δ⁻¹((γ − h) v + h t u)`;
* `uu1`, `uu2`, `vv1`, `vv2`, `uv1`, `uv2`: the contractions `uᵀ K⁻ʲ u`, `vᵀ K⁻ʲ v`, `uᵀ K⁻ʲ v`
  for `j = 1, 2`.

`pairMatrix_eq` identifies the paired precision matrix with `K` for the sphere axes. These are
the formulas the determinant-MGF replay uses in `orientation`; with the verified moment table
they turn each moment at `K(z)⁻¹` into a rational function of `t`. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace FCP.BFSSFixed52PairInverse

open Matrix
open scoped Matrix
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments FCP.BFSSFixed52SphereLaw
open FCP.BFSSFixed52HaffPowerSum

/-- `γ I − h u uᵀ − k v vᵀ`. -/
def pm (γ h k : ℝ) (u v : Color → ℝ) : Mat :=
  γ • (1 : Mat) - (h • vecMulVec u u + k • vecMulVec v v)

/-- `Δ = (γ − h)(γ − k) − h k t²`. -/
def delta (γ h k t : ℝ) : ℝ := (γ - h) * (γ - k) - h * k * t ^ 2

variable (γ h k : ℝ) {u v : Color → ℝ}

theorem pm_det (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    (pm γ h k u v).det = γ * delta γ h k (u ⬝ᵥ v) := by
  simp only [dotProduct, Fin.sum_univ_three] at hu hv ⊢
  rw [det_fin_three]
  simp only [pm, delta, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply,
    smul_eq_mul]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero]
  linear_combination (-γ ^ 2 * h + γ * h * k * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)) * hu +
    (-γ ^ 2 * k + γ * h * k) * hv

theorem pm_trace (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    (pm γ h k u v).trace = 3 * γ - h - k := by
  simp only [dotProduct, Fin.sum_univ_three] at hu hv
  simp only [pm, trace, diag, Fin.sum_univ_three, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    vecMulVec_apply, smul_eq_mul, ↓reduceIte, mul_one]
  linear_combination (-h) * hu + (-k) * hv

theorem pm_e2 (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    e2 (pm γ h k u v) = γ * (2 * γ - h - k) + delta γ h k (u ⬝ᵥ v) := by
  simp only [dotProduct, Fin.sum_univ_three] at hu hv ⊢
  simp only [e2, pm, delta, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply,
    smul_eq_mul]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero]
  linear_combination (-2 * γ * h + h * k * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)) * hu +
    (-2 * γ * k + h * k) * hv

theorem inv_trace (A : Mat) (hA : A.det ≠ 0) : (A⁻¹).trace = e2 A / A.det := by
  have h := hA
  rw [det_fin_three] at h
  rw [inv_def, Ring.inverse_eq_inv', trace_smul, adjugate_fin_three, det_fin_three]
  simp [trace, Fin.sum_univ_three, e2]
  field_simp
  ring

theorem e2_smul (c : ℝ) (B : Mat) : e2 (c • B) = c ^ 2 * e2 B := by
  simp only [e2, Matrix.smul_apply, smul_eq_mul]
  ring

theorem e2_adjugate (A : Mat) : e2 A.adjugate = A.det * A.trace := by
  rw [adjugate_fin_three, det_fin_three]
  simp [e2, trace, Fin.sum_univ_three]
  ring

theorem inv_e2 (A : Mat) (hA : A.det ≠ 0) : e2 (A⁻¹) = A.trace / A.det := by
  rw [inv_def, Ring.inverse_eq_inv', e2_smul, e2_adjugate]
  field_simp

theorem inv_det (A : Mat) : (A⁻¹).det = (A.det)⁻¹ := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv']

theorem pm_mulVec (w : Color → ℝ) :
    pm γ h k u v *ᵥ w = γ • w - ((h * (u ⬝ᵥ w)) • u + (k * (v ⬝ᵥ w)) • v) := by
  simp only [pm, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, smul_smul,
    op_smul_eq_smul]

variable {γ h k}

theorem pm_det_ne (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hg : γ ≠ 0)
    (hd : delta γ h k (u ⬝ᵥ v) ≠ 0) : (pm γ h k u v).det ≠ 0 := by
  rw [pm_det γ h k hu hv]
  exact mul_ne_zero hg hd

theorem inv_of_mulVec {K : Mat} (hK : K.det ≠ 0) {w y : Color → ℝ} (h : K *ᵥ w = y) :
    K⁻¹ *ᵥ y = w := by
  rw [← h, mulVec_mulVec, nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK), one_mulVec]

theorem inv_u (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hg : γ ≠ 0)
    (hd : delta γ h k (u ⬝ᵥ v) ≠ 0) :
    (pm γ h k u v)⁻¹ *ᵥ u =
      (delta γ h k (u ⬝ᵥ v))⁻¹ • ((γ - k) • u + (k * (u ⬝ᵥ v)) • v) := by
  apply inv_of_mulVec (pm_det_ne hu hv hg hd)
  rw [pm_mulVec]
  have h1 : u ⬝ᵥ ((delta γ h k (u ⬝ᵥ v))⁻¹ • ((γ - k) • u + (k * (u ⬝ᵥ v)) • v)) =
      (delta γ h k (u ⬝ᵥ v))⁻¹ * ((γ - k) + k * (u ⬝ᵥ v) ^ 2) := by
    simp only [dotProduct_smul, dotProduct_add, hu, smul_eq_mul]
    ring
  have h2 : v ⬝ᵥ ((delta γ h k (u ⬝ᵥ v))⁻¹ • ((γ - k) • u + (k * (u ⬝ᵥ v)) • v)) =
      (delta γ h k (u ⬝ᵥ v))⁻¹ * ((γ - k) * (u ⬝ᵥ v) + k * (u ⬝ᵥ v)) := by
    simp only [dotProduct_smul, dotProduct_add, hv, smul_eq_mul, dotProduct_comm v u]
    ring
  rw [h1, h2]
  unfold delta at hd ⊢
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem delta_comm (t : ℝ) : delta γ h k t = delta γ k h t := by
  unfold delta
  ring

theorem pm_comm : pm γ h k u v = pm γ k h v u := by
  unfold pm
  rw [add_comm]

theorem inv_v (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hg : γ ≠ 0)
    (hd : delta γ h k (u ⬝ᵥ v) ≠ 0) :
    (pm γ h k u v)⁻¹ *ᵥ v =
      (delta γ h k (u ⬝ᵥ v))⁻¹ • ((γ - h) • v + (h * (u ⬝ᵥ v)) • u) := by
  have hd' : delta γ k h (v ⬝ᵥ u) ≠ 0 := by rwa [dotProduct_comm, ← delta_comm]
  rw [pm_comm, inv_u hv hu hg hd', dotProduct_comm v u, ← delta_comm]

theorem uu1 (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hg : γ ≠ 0)
    (hd : delta γ h k (u ⬝ᵥ v) ≠ 0) :
    u ⬝ᵥ ((pm γ h k u v)⁻¹ *ᵥ u) =
      ((γ - k) + k * (u ⬝ᵥ v) ^ 2) / delta γ h k (u ⬝ᵥ v) := by
  rw [inv_u hu hv hg hd]
  simp only [dotProduct_smul, dotProduct_add, hu, smul_eq_mul]
  field_simp

theorem vv1 (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hg : γ ≠ 0)
    (hd : delta γ h k (u ⬝ᵥ v) ≠ 0) :
    v ⬝ᵥ ((pm γ h k u v)⁻¹ *ᵥ v) =
      ((γ - h) + h * (u ⬝ᵥ v) ^ 2) / delta γ h k (u ⬝ᵥ v) := by
  rw [inv_v hu hv hg hd]
  simp only [dotProduct_smul, dotProduct_add, hv, smul_eq_mul, dotProduct_comm v u]
  field_simp

theorem uv1 (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hg : γ ≠ 0)
    (hd : delta γ h k (u ⬝ᵥ v) ≠ 0) :
    u ⬝ᵥ ((pm γ h k u v)⁻¹ *ᵥ v) = γ * (u ⬝ᵥ v) / delta γ h k (u ⬝ᵥ v) := by
  rw [inv_v hu hv hg hd]
  simp only [dotProduct_smul, dotProduct_add, hu, smul_eq_mul]
  field_simp
  ring

theorem inv2_u (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hg : γ ≠ 0)
    (hd : delta γ h k (u ⬝ᵥ v) ≠ 0) :
    ((pm γ h k u v)⁻¹ * (pm γ h k u v)⁻¹) *ᵥ u =
      (delta γ h k (u ⬝ᵥ v))⁻¹ • ((γ - k) • ((pm γ h k u v)⁻¹ *ᵥ u) +
        (k * (u ⬝ᵥ v)) • ((pm γ h k u v)⁻¹ *ᵥ v)) := by
  conv_lhs => rw [← mulVec_mulVec, inv_u hu hv hg hd]
  rw [mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul]

theorem uu2 (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hg : γ ≠ 0)
    (hd : delta γ h k (u ⬝ᵥ v) ≠ 0) :
    u ⬝ᵥ (((pm γ h k u v)⁻¹ * (pm γ h k u v)⁻¹) *ᵥ u) =
      ((γ - k) ^ 2 + k * (2 * γ - k) * (u ⬝ᵥ v) ^ 2) / delta γ h k (u ⬝ᵥ v) ^ 2 := by
  rw [inv2_u hu hv hg hd]
  simp only [dotProduct_smul, dotProduct_add, smul_eq_mul, uu1 hu hv hg hd, uv1 hu hv hg hd]
  field_simp
  ring

theorem uv2 (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hg : γ ≠ 0)
    (hd : delta γ h k (u ⬝ᵥ v) ≠ 0) :
    v ⬝ᵥ (((pm γ h k u v)⁻¹ * (pm γ h k u v)⁻¹) *ᵥ u) =
      ((γ ^ 2 - h * k) * (u ⬝ᵥ v) + h * k * (u ⬝ᵥ v) ^ 3) / delta γ h k (u ⬝ᵥ v) ^ 2 := by
  rw [inv2_u hu hv hg hd]
  have hvu : v ⬝ᵥ ((pm γ h k u v)⁻¹ *ᵥ u) = γ * (u ⬝ᵥ v) / delta γ h k (u ⬝ᵥ v) := by
    rw [inv_u hu hv hg hd]
    simp only [dotProduct_smul, dotProduct_add, hv, smul_eq_mul, dotProduct_comm v u]
    field_simp
    ring
  simp only [dotProduct_smul, dotProduct_add, smul_eq_mul, hvu, vv1 hu hv hg hd]
  unfold delta at hd ⊢
  field_simp
  ring

theorem vv2 (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hg : γ ≠ 0)
    (hd : delta γ h k (u ⬝ᵥ v) ≠ 0) :
    v ⬝ᵥ (((pm γ h k u v)⁻¹ * (pm γ h k u v)⁻¹) *ᵥ v) =
      ((γ - h) ^ 2 + h * (2 * γ - h) * (u ⬝ᵥ v) ^ 2) / delta γ h k (u ⬝ᵥ v) ^ 2 := by
  have hd' : delta γ k h (v ⬝ᵥ u) ≠ 0 := by rwa [dotProduct_comm, ← delta_comm]
  rw [pm_comm, uu2 hv hu hg hd', dotProduct_comm v u, ← delta_comm]

/-! ### The sphere axes -/

theorem axis_dot (n m : Axis) : dot n m = n.val.ofLp ⬝ᵥ m.val.ofLp := by
  simp [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem axis_unit (n : Axis) : n.val.ofLp ⬝ᵥ n.val.ofLp = 1 := by
  rw [← axis_dot]
  unfold dot
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp n.property, one_pow]

theorem pairMatrix_eq (a b c : ℝ) (z : Pair) :
    pairMatrix a b c z = pm ((a + c) / 2) ((a - b) / 2) ((c - b) / 2) z.1.val.ofLp z.2.val.ofLp :=
  rfl

#print axioms pm_det
#print axioms pm_trace
#print axioms pm_e2
#print axioms inv_trace
#print axioms inv_e2
#print axioms inv_u
#print axioms inv_v
#print axioms uu1
#print axioms vv1
#print axioms uv1
#print axioms uu2
#print axioms uv2
#print axioms vv2
#print axioms axis_unit
#print axioms axis_dot

end FCP.BFSSFixed52PairInverse

end
