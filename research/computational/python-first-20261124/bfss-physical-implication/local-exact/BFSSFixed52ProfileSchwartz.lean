import BFSSFixed52GaussDecay
import BFSSFixed52ProfileGradient
import BFSSFixed52NativeProfileBinding

/-! FIXED52 trial regularity, part 2: the averaged Gaussian profile is a Schwartz function.

For widths `0 < b ≤ a`, `averaged a b x = ∫ exp(−profile a b n x / 2) d law(n)` is the compact
average of the smooth family `Hj (x, y) = exp(−(a Σ x² − (a−b) Σᵢ (y · xᵢ)²)/2)` over the unit
sphere. Its slices satisfy `∂ g = g · ℓₙ` with `‖ℓₙ‖ ≤ Λ` uniformly and `g ≤ exp(−(b/2)‖x‖²)`,
so `averageSchwartz` applies (`profileSchwartz`). The native `gaussianProfile w` is the same
function (`gaussianProfile_eq`). Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52ProfileSchwartz

noncomputable section

open MeasureTheory
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume
open FCP.BFSSFixed52ProfileGradient FCP.BFSSFixed52GaussDecay
open scoped ContDiff

/-- The joint smooth family on `Boson × Space`. -/
def Hj (a b : ℝ) (z : Boson × Space) : ℝ :=
  Real.exp (-(a * (∑ i : Fin 9, ∑ j : Color, z.1 (i, j) ^ 2) -
    (a - b) * ∑ i : Fin 9, (∑ j : Color, z.2 j * z.1 (i, j)) ^ 2) / 2)

theorem Hj_contDiff (a b : ℝ) : ContDiff ℝ ∞ (Hj a b) := by
  unfold Hj
  fun_prop

theorem slice_eq (a b : ℝ) (n : Axis) (x : Boson) :
    slice (Hj a b) (fun n : Axis => (n : Space)) n x = integrand a b x n := rfl

/-- The slope of the slices, as a continuous linear map. -/
def ell (a b : ℝ) (n : Axis) : Boson →L[ℝ] Boson →L[ℝ] ℝ :=
  (-(1 / 2 : ℝ)) • (a • (∑ i : Fin 9, ∑ j : Color, (2 : ℝ) • (coord i j).smulRight (coord i j)) -
    (a - b) • ∑ i : Fin 9, (2 : ℝ) • (direction n i).smulRight (direction n i))

theorem ell_apply (a b : ℝ) (n : Axis) (x : Boson) :
    ell a b n x = (-(1 / 2 : ℝ)) • profD a b n x := by
  simp only [ell, profD, squareD, smul_apply, sub_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_smul, Finset.smul_sum, mul_assoc]

theorem slice_fderiv (a b : ℝ) (n : Axis) (x : Boson) :
    fderiv ℝ (slice (Hj a b) (fun n : Axis => (n : Space)) n) x =
      slice (Hj a b) (fun n : Axis => (n : Space)) n x • ell a b n x := by
  have h : slice (Hj a b) (fun n : Axis => (n : Space)) n = fun y => integrand a b y n := rfl
  rw [h, (integrand_hasFDerivAt a b x n).fderiv, ell_apply]
  rfl

theorem coord_norm (i : Fin 9) (j : Color) : ‖coord i j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [coord_apply, one_mul]
    exact PiLp.norm_apply_le x (i, j)

theorem direction_norm (n : Axis) (i : Fin 9) : ‖direction n i‖ ≤ 3 := by
  have hn : ∀ j, |n.val j| ≤ 1 := fun j => by
    have h := PiLp.norm_apply_le n.val j
    rw [Real.norm_eq_abs] at h
    have h1 : ‖n.val‖ = 1 := by simp
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [direction_apply, Real.norm_eq_abs]
  calc |∑ j : Color, n.val j * x (i, j)| ≤ ∑ j : Color, |n.val j * x (i, j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Color, ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        have := PiLp.norm_apply_le x (i, j)
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (x (i, j)), hn j]
    _ = 3 * ‖x‖ := by simp

/-- A uniform bound for the slopes. -/
def Λ (a b : ℝ) : ℝ := |a| + 81 * |a - b|

theorem Λ_nonneg (a b : ℝ) : 0 ≤ Λ a b := by unfold Λ; positivity

theorem inner_sum (x y : Boson) :
    |∑ i : Fin 9, ∑ j : Color, x (i, j) * y (i, j)| ≤ ‖x‖ * ‖y‖ := by
  have h : (∑ i : Fin 9, ∑ j : Color, x (i, j) * y (i, j)) = inner ℝ x y := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  rw [h]
  exact abs_real_inner_le_norm x y

theorem ell_apply_apply (a b : ℝ) (n : Axis) (x y : Boson) :
    |ell a b n x y| ≤ Λ a b * ‖x‖ * ‖y‖ := by
  rw [ell_apply, smul_apply, profD_apply, smul_eq_mul]
  have h1 := inner_sum x y
  have hd : ∀ (z : Boson) (i : Fin 9), |∑ k : Color, n.val k * z (i, k)| ≤ 3 * ‖z‖ := fun z i => by
    have := (direction n i).le_opNorm z
    rw [direction_apply, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_right (direction_norm n i) (norm_nonneg z))
  have h2 : |∑ i : Fin 9, (∑ k : Color, n.val k * x (i, k)) * (∑ k : Color, n.val k * y (i, k))| ≤
      81 * (‖x‖ * ‖y‖) := by
    calc _ ≤ ∑ i : Fin 9, |(∑ k : Color, n.val k * x (i, k)) * (∑ k : Color, n.val k * y (i, k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 9, (3 * ‖x‖) * (3 * ‖y‖) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hd x i) (hd y i) (abs_nonneg _) (by positivity)
      _ = 81 * (‖x‖ * ‖y‖) := by simp; ring
  have hxy : 0 ≤ ‖x‖ * ‖y‖ := by positivity
  calc |-(1 / 2) * (2 * (a * ∑ i : Fin 9, ∑ j : Color, x (i, j) * y (i, j) -
        (a - b) * ∑ i : Fin 9, (∑ k : Color, n.val k * x (i, k)) * ∑ k : Color, n.val k * y (i, k)))|
      = |a * ∑ i : Fin 9, ∑ j : Color, x (i, j) * y (i, j) -
        (a - b) * ∑ i : Fin 9, (∑ k : Color, n.val k * x (i, k)) * ∑ k : Color, n.val k * y (i, k)| := by
        rw [← abs_neg]; congr 1; ring
    _ ≤ |a| * (‖x‖ * ‖y‖) + |a - b| * (81 * (‖x‖ * ‖y‖)) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = Λ a b * ‖x‖ * ‖y‖ := by unfold Λ; ring

theorem ell_norm (a b : ℝ) (n : Axis) : ‖ell a b n‖ ≤ Λ a b :=
  ContinuousLinearMap.opNorm_le_bound _ (Λ_nonneg a b) fun x =>
    ContinuousLinearMap.opNorm_le_bound _ (by have := Λ_nonneg a b; positivity) fun y => by
      rw [Real.norm_eq_abs]
      exact ell_apply_apply a b n x y

theorem norm_sq_boson (x : Boson) : ‖x‖ ^ 2 = ∑ i : Fin 9, ∑ j : Color, x (i, j) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs]

theorem unit_sum (n : Axis) : ∑ k : Color, n.val k ^ 2 = 1 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) n.val
  have h1 : ‖n.val‖ = 1 := by simp
  rw [h1] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith

theorem profile_lower {a b : ℝ} (hba : b ≤ a) (n : Axis) (x : Boson) :
    b * ‖x‖ ^ 2 ≤ profile a b n x := by
  have hP : (∑ i : Fin 9, (∑ k : Color, n.val k * x (i, k)) ^ 2) ≤ ∑ i : Fin 9, ∑ k : Color, x (i, k) ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Color => n.val k) (fun k => x (i, k))
      rw [unit_sum, one_mul] at this
      exact this
  rw [norm_sq_boson]
  unfold profile
  nlinarith [mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hba)]

theorem slice_le {a b : ℝ} (hba : b ≤ a) (n : Axis) (x : Boson) :
    |slice (Hj a b) (fun n : Axis => (n : Space)) n x| ≤ Real.exp (-(b / 2) * ‖x‖ ^ 2) := by
  rw [slice_eq, integrand, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have := profile_lower hba n x
  linarith

/-- **The averaged profile as a Schwartz function.** -/
def profileSchwartz {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) : SchwartzMap Boson ℝ :=
  averageSchwartz law (Hj a b) (fun n : Axis => (n : Space)) (Hj_contDiff a b) continuous_subtype_val
    (ell a b) (Λ_nonneg a b) (half_pos hb) (ell_norm a b) (fun n x => slice_fderiv a b n x)
    (fun n x => slice_le hba n x)

theorem profileSchwartz_apply {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (x : Boson) :
    profileSchwartz hb hba x = averaged a b x := rfl

/-- The native profile of a section width. -/
theorem gaussianProfile_schwartz (w : ℚ × ℚ) (hb : (0 : ℝ) < w.2) (hba : (w.2 : ℝ) ≤ w.1) (x : Boson) :
    FCP.BFSSFixed52.gaussianProfile w x = profileSchwartz hb hba x := by
  rw [profileSchwartz_apply]
  exact FCP.BFSSFixed52NativeProfileBinding.gaussianProfile_eq w.1 w.2 x

end

#print axioms profileSchwartz_apply
#print axioms gaussianProfile_schwartz

end FCP.BFSSFixed52ProfileSchwartz
