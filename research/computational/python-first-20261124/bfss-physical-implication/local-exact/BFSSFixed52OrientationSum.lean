import BFSSFixed52PairInverse

/-! FIXED52 O9 step 2 (owner option B): integration of finite rational orientation sums over
the uniform pair of axes.

A term `T = (c, r, L, q)` stands for `c · t^(2r) / (Δ(t)^L γ^q)`; after multiplication by the
Gaussian factor `π^(27/2) / (γΔ)^(9/2)` it is `termFun a b c T t`, the integrand family of
`sphere_rational_replay`. For rational widths `0 < b ≤ a, c` and a list `R` of terms with
`r ≤ 3 + L`:

* `delta_pos`: `Δ(n·m) ≥ γ b > 0` on the sphere pair;
* `rf_integrable`: the summed integrand is integrable for `law.prod law`;
* `rf_integral`: `∫ Σ_T termFun T (n·m) = gaussianCommonScale b · Σ_T c_T · rationalOrientation`.

Together with the inverse formulas of `BFSSFixed52PairInverse` and the verified moment table,
this turns each contracted Gaussian moment into an exact rational multiple of the common
scale. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace FCP.BFSSFixed52OrientationSum

open MeasureTheory
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52OrientationMoment
open FCP.BFSSFixed52ScalarMargin

/-- Orientation terms `(c, r, L, q)`. -/
abbrev RF := List (ℚ × ℕ × ℕ × ℕ)

/-- The term `c · t^(2r)/(Δ^L γ^q)` times the Gaussian factor, as in `sphere_rational_replay`. -/
def termFun (a b c : ℚ) (T : ℚ × ℕ × ℕ × ℕ) (t : ℝ) : ℝ :=
  let γ : ℝ := ((a : ℝ) + (c : ℝ)) / 2
  let h : ℝ := ((a : ℝ) - (b : ℝ)) / 2
  let k : ℝ := ((c : ℝ) - (b : ℝ)) / 2
  let d := (γ - h) * (γ - k)
  let p := h * k
  (T.1 : ℝ) * ((Real.pi ^ 13 * Real.sqrt Real.pi / (γ ^ 4 * Real.sqrt γ)) *
    (t ^ (2 * T.2.1) / ((d - p * t ^ 2) ^ (4 + T.2.2.1) * Real.sqrt (d - p * t ^ 2))) /
      γ ^ T.2.2.2)

/-- Exact value `Σ_T c_T · rationalOrientation a b c r L q`. -/
def rfValue (a b c : ℚ) (R : RF) : ℚ :=
  (R.map fun T => T.1 * rationalOrientation a b c T.2.1 T.2.2.1 T.2.2.2).sum

theorem dot_sq_le (n m : Axis) : dot n m ^ 2 ≤ 1 := by
  have h := abs_real_inner_le_norm (n : Space) (m : Space)
  rw [mem_sphere_zero_iff_norm.mp n.property, mem_sphere_zero_iff_norm.mp m.property,
    mul_one] at h
  exact (sq_le_one_iff_abs_le_one _).mpr h

theorem delta_pos {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (z : Pair) :
    0 < (((a : ℝ) + c) / 2 - ((a : ℝ) - b) / 2) * (((a : ℝ) + c) / 2 - ((c : ℝ) - b) / 2) -
      ((a : ℝ) - b) / 2 * (((c : ℝ) - b) / 2) * dot z.1 z.2 ^ 2 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have hc' : (b : ℝ) ≤ c := by exact_mod_cast hbc
  have ht := dot_sq_le z.1 z.2
  have hp : 0 ≤ ((a : ℝ) - b) / 2 * (((c : ℝ) - b) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hgb : 0 < ((a : ℝ) + c) / 2 * b := mul_pos (by linarith) hb'
  nlinarith [mul_le_mul_of_nonneg_left ht hp]

theorem term_continuous {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c)
    (T : ℚ × ℕ × ℕ × ℕ) : Continuous fun z : Pair => termFun a b c T (dot z.1 z.2) := by
  have hdot : Continuous fun z : Pair => dot z.1 z.2 := by unfold dot; fun_prop
  unfold termFun
  dsimp only
  refine continuous_const.mul (Continuous.div_const (continuous_const.mul ?_) _)
  refine Continuous.div (hdot.pow _) ?_ fun z => ?_
  · exact ((continuous_const.sub (continuous_const.mul (hdot.pow 2))).pow _).mul
      (continuous_const.sub (continuous_const.mul (hdot.pow 2))).sqrt
  · have hz := delta_pos hb hba hbc z
    exact mul_ne_zero (pow_ne_zero _ hz.ne') (Real.sqrt_pos.mpr hz).ne'

theorem rf_continuous {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (R : RF) :
    Continuous fun z : Pair => (R.map fun T => termFun a b c T (dot z.1 z.2)).sum := by
  induction R with
  | nil => simpa using continuous_const
  | cons T R ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (term_continuous hb hba hbc T).add ih

theorem rf_integrable {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (R : RF) :
    Integrable (fun z : Pair => (R.map fun T => termFun a b c T (dot z.1 z.2)).sum)
      (law.prod law) :=
  (rf_continuous hb hba hbc R).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem term_integral {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c)
    (T : ℚ × ℕ × ℕ × ℕ) (hr : T.2.1 ≤ 3 + T.2.2.1) :
    (∫ z, termFun a b c T (dot z.1 z.2) ∂law.prod law) =
      gaussianCommonScale (b : ℝ) *
        ((T.1 * rationalOrientation a b c T.2.1 T.2.2.1 T.2.2.2 : ℚ) : ℝ) := by
  have H := sphere_rational_replay hb hba hbc T.2.1 T.2.2.1 T.2.2.2 hr
  dsimp only at H
  unfold termFun
  dsimp only
  rw [integral_const_mul, integral_div, integral_const_mul, H]
  push_cast
  ring

/-- Integration of a finite orientation sum. -/
theorem rf_integral {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (R : RF)
    (hR : ∀ T ∈ R, T.2.1 ≤ 3 + T.2.2.1) :
    (∫ z, (R.map fun T => termFun a b c T (dot z.1 z.2)).sum ∂law.prod law) =
      gaussianCommonScale (b : ℝ) * (rfValue a b c R : ℝ) := by
  induction R with
  | nil => simp [rfValue]
  | cons T R ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add ((term_continuous hb hba hbc T).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (rf_integrable hb hba hbc R),
      term_integral hb hba hbc T (hR T List.mem_cons_self),
      ih fun T' hT' => hR T' (List.mem_cons_of_mem _ hT')]
    simp only [rfValue, List.map_cons, List.sum_cons]
    push_cast
    ring

#print axioms delta_pos
#print axioms rf_integrable
#print axioms term_integral
#print axioms rf_integral

end FCP.BFSSFixed52OrientationSum

end
