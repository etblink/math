import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! FIXED52 weighted correction algebra (owner option B): generic pointwise identities for the
weighted charge identity at `W = s` (`∂_d s = 2 x_d`), stated for an arbitrary complex inner product
space so that no computation runs on the large native fermion space.

* `re_inner_corr_t`: `Re⟪p, (Σ_d x_d A_d − c) w⟫ = Σ_d x_d Re⟪p, A_d w⟫ − c Re⟪p, w⟫`;
* `re_inner_corr_v`: `Re⟪p, i Σ_d x_d G_d⟫ = Σ_d x_d Re(i ⟪p, G_d⟫)`;
* `weight_corr_sum`: the scalar regrouping of the three native correction terms into the
  `B_e = Σ_d x_d A_{de} − 16 x_e` and `CV` forms.

Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52WeightAlgebra

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

theorem re_inner_corr_t (x : ι → ℝ) (A : ι → V →L[ℂ] V) (c : ℝ) (p w : V) :
    RCLike.re ⟪p, ((∑ d : ι, (x d : ℂ) • A d) - (c : ℂ) • (1 : V →L[ℂ] V)) w⟫_ℂ =
      ∑ d : ι, x d * RCLike.re ⟪p, A d w⟫_ℂ - c * RCLike.re ⟪p, w⟫_ℂ := by
  rw [sub_apply, sum_apply, inner_sub_right, inner_sum,
    map_sub, map_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun d _ => ?_) ?_
  · rw [smul_apply, inner_smul_right, RCLike.re_to_complex,
      RCLike.re_to_complex, Complex.re_ofReal_mul]
  · rw [smul_apply, one_apply_eq_self, inner_smul_right,
      RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul]

theorem re_inner_corr_v (x : ι → ℝ) (G : ι → V) (p : V) :
    RCLike.re ⟪p, Complex.I • ∑ d : ι, (x d : ℂ) • G d⟫_ℂ =
      ∑ d : ι, x d * RCLike.re (Complex.I * ⟪p, G d⟫_ℂ) := by
  rw [inner_smul_right, inner_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [inner_smul_right, mul_left_comm, RCLike.re_to_complex, RCLike.re_to_complex,
    Complex.re_ofReal_mul]

theorem weight_corr_sum (x : ι → ℝ) (R1 : ι → ℝ) (R2 : ι → ι → ℝ) (R3 : ι → ℝ) :
    (1 / 2 : ℝ) * ∑ d : ι, (2 * x d) * R1 d - (1 / 32 : ℝ) * ∑ d : ι, ∑ e : ι, (2 * x d) * R2 d e -
        (1 / (16 * Real.sqrt 2) : ℝ) * ∑ d : ι, (2 * x d) * R3 d =
      (-1 / 16 : ℝ) * ∑ e : ι, (∑ d : ι, x d * R2 d e - 16 * x e * R1 e) +
        (-1 / (8 * Real.sqrt 2) : ℝ) * ∑ d : ι, x d * R3 d := by
  have h1 : ∑ d : ι, (2 * x d) * R1 d = 2 * ∑ d : ι, x d * R1 d := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
  have h2 : ∑ d : ι, ∑ e : ι, (2 * x d) * R2 d e = 2 * ∑ e : ι, ∑ d : ι, x d * R2 d e := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
  have h3 : ∑ d : ι, (2 * x d) * R3 d = 2 * ∑ d : ι, x d * R3 d := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
  have h4 : ∑ e : ι, (∑ d : ι, x d * R2 d e - 16 * x e * R1 e) =
      ∑ e : ι, ∑ d : ι, x d * R2 d e - 16 * ∑ e : ι, x e * R1 e := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun e _ => by ring)
  rw [h1, h2, h3, h4]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ### Correction maps on a Euclidean space -/

section Maps

variable {κ : Type} [Fintype κ]

local notation "E" => EuclideanSpace ℂ κ

theorem real_inner_euclidean' (p q : E) : inner ℝ p q = RCLike.re ⟪p, q⟫_ℂ := by
  simp only [PiLp.inner_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- `Σ_d x_d A_d − c` as a real-linear map. -/
noncomputable def btMap (x : ι → ℝ) (A : ι → E →L[ℂ] E) (c : ℝ) : E →ₗ[ℝ] E :=
  ((((∑ d : ι, (x d : ℂ) • A d) - (c : ℂ) • (1 : E →L[ℂ] E) : E →L[ℂ] E)) :
    E →ₗ[ℂ] E).restrictScalars ℝ

/-- `i Σ_d x_d G_d` as a real-linear map. -/
noncomputable def cvMap (x : ι → ℝ) (G : ι → E →L[ℂ] E) : E →ₗ[ℝ] E :=
  (((Complex.I • ∑ d : ι, (x d : ℂ) • G d : E →L[ℂ] E)) : E →ₗ[ℂ] E).restrictScalars ℝ

theorem inner_btMap (x : ι → ℝ) (A : ι → E →L[ℂ] E) (c : ℝ) (p w : E) :
    inner ℝ p (btMap x A c w) = ∑ d : ι, x d * RCLike.re ⟪p, A d w⟫_ℂ - c * RCLike.re ⟪p, w⟫_ℂ :=
  (real_inner_euclidean' p _).trans (re_inner_corr_t x A c p w)

theorem inner_cvMap (x : ι → ℝ) (G : ι → E →L[ℂ] E) (p w : E) :
    inner ℝ p (cvMap x G w) = ∑ d : ι, x d * RCLike.re (Complex.I * ⟪p, G d w⟫_ℂ) := by
  rw [real_inner_euclidean', ← re_inner_corr_v x (fun d => G d w) p]
  congr 2
  change (Complex.I • ∑ d : ι, (x d : ℂ) • G d) w = _
  rw [smul_apply, sum_apply]
  simp only [smul_apply]

theorem sum_comp_apply {σ : Type*} [Fintype σ] (T B : σ → E →L[ℂ] E) (w : E) :
    (∑ α : σ, (T α).comp (B α)) w = ∑ α : σ, T α (B α w) := by
  rw [sum_apply]
  rfl

end Maps


#print axioms re_inner_corr_t
#print axioms re_inner_corr_v
#print axioms weight_corr_sum
#print axioms inner_btMap
#print axioms inner_cvMap

end FCP.BFSSFixed52WeightAlgebra
