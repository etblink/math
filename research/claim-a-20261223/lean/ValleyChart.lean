import FrameField
import RotationalSourceBinding

/-! LOCAL CANDIDATE, not qualified. Coordinates `x = u ⊗ n + y` for a fixed unit colour vector `n = R_c`, `u ∈ ℝ⁹`, `y ⊥ n` in colour.

They preserve Lebesgue measure, so integrals over the configuration space are iterated integrals over the frozen vector `u` and the slice.
On each slice the frame turned towards `u` gives the same integrals, the transverse kinetic density is at most the full one, and
`|u|² |z|²` (transverse to `u`) is at most the original potential. Geometry only. -/
set_option autoImplicit false

namespace FCP.ValleyChart
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.SliceBound FCP.FrameChange FCP.FrameSlice FCP.FrameField
open scoped RealInnerProductSpace

/-- An orthogonal matrix preserves sums of squared norms. -/
theorem orth_sum_sq {𝕜 E n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {S : Matrix n n ℝ} (hS : S * S.transpose = 1) (v : n → E) :
    ∑ k, ‖∑ j, ((S k j : ℝ) : 𝕜) • v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  have h2 : S.transpose * S.transpose.transpose = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hS
  have e : ∑ k, inner 𝕜 (∑ i, ((S k i : ℝ) : 𝕜) • v i) (∑ j, ((S k j : ℝ) : 𝕜) • v j) = ∑ j, inner 𝕜 (v j) (v j) := by
    have e1 : ∀ k, inner 𝕜 (∑ i, ((S k i : ℝ) : 𝕜) • v i) (∑ j, ((S k j : ℝ) : 𝕜) • v j) =
        ∑ i, ∑ j, (((S k i * S k j : ℝ) : 𝕜) * inner 𝕜 (v i) (v j)) := fun k => by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, RCLike.ofReal_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have h : ∀ j, ∑ k, (((S k i * S k j : ℝ) : 𝕜) * inner 𝕜 (v i) (v j)) = if i = j then inner 𝕜 (v i) (v j) else 0 := fun j => by
      have h3 := row h2 i j
      simp only [Matrix.transpose_apply] at h3
      rw [← Finset.sum_mul, ← RCLike.ofReal_sum, h3]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have e2 := congrArg RCLike.re e
  simpa only [map_sum, inner_self_eq_norm_sq] using e2

/-- Both indices at once. -/
theorem orth_sum_sq₂ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {S : Matrix (Fin 9) (Fin 9) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (hS : S * S.transpose = 1) (hR : R * R.transpose = 1) (v : Fin 9 → Fin 3 → E) :
    ∑ k, ∑ a, ‖∑ j, ∑ b, ((S k j * R a b : ℝ) : 𝕜) • v j b‖ ^ 2 = ∑ j, ∑ b, ‖v j b‖ ^ 2 := by
  have e : ∀ k a, ∑ j, ∑ b, ((S k j * R a b : ℝ) : 𝕜) • v j b = ∑ j, ((S k j : ℝ) : 𝕜) • ∑ b, ((R a b : ℝ) : 𝕜) • v j b := fun k a =>
    Finset.sum_congr rfl fun j _ => by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [smul_smul, RCLike.ofReal_mul]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [orth_sum_sq (𝕜 := 𝕜) hS]
  rw [Finset.sum_comm]
  simp only [orth_sum_sq (𝕜 := 𝕜) hR]

theorem frameLin_norm {S : Matrix (Fin 9) (Fin 9) ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (hS : S * S.transpose = 1) (hR : R * R.transpose = 1)
    (X : Boson 2) : ‖frameLin S R X‖ = ‖X‖ := by
  have h : ‖frameLin S R X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 := orth_sum_sq₂ (𝕜 := ℝ) (E := ℝ) hS hR (fun j b => frameLin S R X (j, b))
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_)
    exact congrArg (· ^ 2) (double_row hS hR X k a)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

abbrev U := EuclideanSpace ℝ (Fin 9)

variable {R : Matrix (Fin 3) (Fin 3) ℝ}

/-- `(u, y) ↦ u ⊗ R_c + Σ y_m ⊗ R_{c_m}`. -/
def chartLin (R : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3) : WithLp 2 (U × Y) →ₗ[ℝ] Boson 2 where
  toFun v := WithLp.toLp 2 fun p => R c p.2 * v.fst p.1 + ∑ m : Fin 2, R (c.succAbove m) p.2 * v.snd (p.1, m)
  map_add' v w := by
    apply PiLp.ext; intro p
    simp only [WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t v := by
    apply PiLp.ext; intro p
    simp only [WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun m _ => by ring

theorem chartLin_apply (c : Fin 3) (v : WithLp 2 (U × Y)) (j : Fin 9) (b : Fin 3) :
    chartLin R c v (j, b) = R c b * v.fst j + ∑ m : Fin 2, R (c.succAbove m) b * v.snd (j, m) := rfl

theorem chartLin_norm (hR : R * R.transpose = 1) (c : Fin 3) (v : WithLp 2 (U × Y)) : ‖chartLin R c v‖ = ‖v‖ := by
  have h2 : R.transpose * R.transpose.transpose = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hR
  have h : ‖chartLin R c v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    let w : Fin 3 → ℝ := Fin.insertNth c (v.fst j) (fun m => v.snd (j, m))
    have h1 := orth_sum_sq (𝕜 := ℝ) (E := ℝ) h2 w
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id, Matrix.transpose_apply] at h1
    rw [Fin.sum_univ_succAbove (fun a => w a ^ 2) c] at h1
    simp only [w, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_succAbove _ c]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The chart, as an isometry onto the configuration space. -/
def chart (hR : R * R.transpose = 1) (c : Fin 3) : WithLp 2 (U × Y) ≃ₗᵢ[ℝ] Boson 2 :=
  LinearIsometry.toLinearIsometryEquiv ⟨chartLin R c, chartLin_norm hR c⟩ (by
    rw [(WithLp.linearEquiv 2 ℝ (U × Y)).finrank_eq, Module.finrank_prod, finrank_euclideanSpace, finrank_euclideanSpace, finrank_euclideanSpace]
    decide)

/-- `u ⊗ R_c + y`. -/
def pt (hR : R * R.transpose = 1) (c : Fin 3) (u : U) (y : Y) : Boson 2 := chart hR c (WithLp.toLp 2 (u, y))

theorem pt_apply (hR : R * R.transpose = 1) (c : Fin 3) (u : U) (y : Y) (j : Fin 9) (b : Fin 3) :
    pt hR c u y (j, b) = R c b * u j + ∑ m : Fin 2, R (c.succAbove m) b * y (j, m) := rfl

/-- **Iterated integration.** -/
theorem integral_chart (hR : R * R.transpose = 1) (c : Fin 3) (F : Boson 2 → ℝ) (hF : Continuous F) (hs : HasCompactSupport F) :
    ∫ x, F x = ∫ u : U, ∫ y : Y, F (pt hR c u y) := by
  have m1 : MeasurePreserving (fun p : U × Y => chart hR c (WithLp.toLp 2 p)) := (chart hR c).measurePreserving.comp (WithLp.volume_preserving_toLp _ _)
  let e : U × Y ≃ₜ Boson 2 := (WithLp.homeomorphProd 2 U Y).symm.trans (chart hR c).toHomeomorph
  have h1 : ∫ p : U × Y, F (chart hR c (WithLp.toLp 2 p)) = ∫ x, F x := m1.integral_comp e.measurableEmbedding F
  have h2 : Integrable (fun p : U × Y => F (chart hR c (WithLp.toLp 2 p))) :=
    (hF.comp e.continuous).integrable_of_hasCompactSupport (hs.comp_homeomorph e)
  rw [← h1]
  exact integral_prod _ h2

theorem chart_integrable (hR : R * R.transpose = 1) (c : Fin 3) (F : Boson 2 → ℝ) (hF : Continuous F) (hs : HasCompactSupport F) :
    Integrable (fun p : U × Y => F (pt hR c p.1 p.2)) :=
  let e : U × Y ≃ₜ Boson 2 := (WithLp.homeomorphProd 2 U Y).symm.trans (chart hR c).toHomeomorph
  (hF.comp e.continuous).integrable_of_hasCompactSupport (hs.comp_homeomorph e)

#print axioms integral_chart
#print axioms chart_integrable
end
end FCP.ValleyChart
