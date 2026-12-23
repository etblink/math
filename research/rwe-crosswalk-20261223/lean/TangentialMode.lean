import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! LOCAL CANDIDATE, not qualified. The ordinary transverse mode and the Gauss-reduced in-plane mode.

On the straight path `r(t)² = b² + v² t²`, `b ≠ 0`: if `f'' = -r² f` then
`g = (f' - (v² t / b²) f) / r` solves `g'' = -(r² + 3 b² v² / r⁴) g` (`tangential_solution`), and the map
`f ↦ g` multiplies Wronskians by the constant `1 + v²/b⁴` (`wronskian_scaling`), so it is injective on solutions and
symplectic up to that constant. A statement about two ordinary differential equations only. -/
set_option autoImplicit false

namespace FCP.TangentialMode
noncomputable section

/-- Separation on the straight path. -/
def r (b v t : ℝ) : ℝ := Real.sqrt (b ^ 2 + v ^ 2 * t ^ 2)

variable {b v : ℝ}

theorem r_sq (t : ℝ) : r b v t ^ 2 = b ^ 2 + v ^ 2 * t ^ 2 := Real.sq_sqrt (by positivity)

theorem r_pos (hb : b ≠ 0) (t : ℝ) : 0 < r b v t := Real.sqrt_pos.mpr (by positivity)

theorem r_deriv (hb : b ≠ 0) (t : ℝ) : HasDerivAt (r b v) (v ^ 2 * t / r b v t) t := by
  have h1 : HasDerivAt (fun s : ℝ => b ^ 2 + v ^ 2 * s ^ 2) (v ^ 2 * (2 * t)) t :=
    (HasDerivAt.const_add (b ^ 2) (HasDerivAt.const_mul (v ^ 2) (hasDerivAt_pow 2 t))).congr_deriv (by norm_num)
  refine (HasDerivAt.sqrt h1 (by positivity)).congr_deriv ?_
  have := (r_pos (v := v) hb t).ne'
  rw [r] at this ⊢
  field_simp

theorem slope_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => v ^ 2 * s / b ^ 2) (v ^ 2 / b ^ 2) t :=
  (HasDerivAt.div_const (HasDerivAt.const_mul (v ^ 2) (hasDerivAt_id t)) (b ^ 2)).congr_deriv (by rw [mul_one])

/-- The transformed mode and its derivative, in terms of `f` and `f1 = f'`. -/
def g (b v : ℝ) (f f1 : ℝ → ℝ) (t : ℝ) : ℝ := (f1 t - v ^ 2 * t / b ^ 2 * f t) / r b v t
def g1 (b v : ℝ) (f f1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-(r b v t ^ 2) * f t - v ^ 2 / b ^ 2 * f t - v ^ 2 * t / b ^ 2 * f1 t) / r b v t -
    (f1 t - v ^ 2 * t / b ^ 2 * f t) * (v ^ 2 * t) / r b v t ^ 3

variable {f f1 : ℝ → ℝ}

theorem g_deriv (hb : b ≠ 0) (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (-(r b v t ^ 2) * f t) t) (t : ℝ) :
    HasDerivAt (g b v f f1) (g1 b v f f1 t) t := by
  have hr := (r_pos (v := v) hb t).ne'
  have hN : HasDerivAt (fun s => f1 s - v ^ 2 * s / b ^ 2 * f s)
      (-(r b v t ^ 2) * f t - (v ^ 2 / b ^ 2 * f t + v ^ 2 * t / b ^ 2 * f1 t)) t :=
    HasDerivAt.fun_sub (hf1 t) (HasDerivAt.fun_mul (slope_deriv t) (hf t))
  refine (HasDerivAt.fun_div hN (r_deriv hb t) hr).congr_deriv ?_
  simp only [g1]
  field_simp
  ring

theorem tangential_solution (hb : b ≠ 0) (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hf1 : ∀ t, HasDerivAt f1 (-(r b v t ^ 2) * f t) t) (t : ℝ) :
    HasDerivAt (g1 b v f f1) (-(r b v t ^ 2 + 3 * b ^ 2 * v ^ 2 / r b v t ^ 4) * g b v f f1 t) t := by
  have hr := (r_pos (v := v) hb t).ne'
  have hd := r_deriv (v := v) hb t
  have hm : HasDerivAt (fun s : ℝ => v ^ 2 * s) (v ^ 2) t :=
    (HasDerivAt.const_mul (v ^ 2) (hasDerivAt_id t)).congr_deriv (by rw [mul_one])
  have hA : HasDerivAt (fun s => -(r b v s ^ 2) * f s - v ^ 2 / b ^ 2 * f s - v ^ 2 * s / b ^ 2 * f1 s)
      ((-(2 * r b v t * (v ^ 2 * t / r b v t)) * f t + -(r b v t ^ 2) * f1 t) - v ^ 2 / b ^ 2 * f1 t -
        (v ^ 2 / b ^ 2 * f1 t + v ^ 2 * t / b ^ 2 * (-(r b v t ^ 2) * f t))) t := by
    refine HasDerivAt.fun_sub (HasDerivAt.fun_sub (HasDerivAt.fun_mul ?_ (hf t))
      (HasDerivAt.const_mul _ (hf t))) (HasDerivAt.fun_mul (slope_deriv t) (hf1 t))
    exact (HasDerivAt.fun_neg (HasDerivAt.fun_pow hd 2)).congr_deriv (by norm_num)
  have hN : HasDerivAt (fun s => f1 s - v ^ 2 * s / b ^ 2 * f s)
      (-(r b v t ^ 2) * f t - (v ^ 2 / b ^ 2 * f t + v ^ 2 * t / b ^ 2 * f1 t)) t :=
    HasDerivAt.fun_sub (hf1 t) (HasDerivAt.fun_mul (slope_deriv t) (hf t))
  have hs := r_sq (b := b) (v := v) t
  refine (HasDerivAt.fun_sub (HasDerivAt.fun_div hA hd hr)
    (HasDerivAt.fun_div (HasDerivAt.fun_mul hN hm) (HasDerivAt.fun_pow hd 3) (pow_ne_zero 3 hr))).congr_deriv ?_
  simp only [g]
  set ρ := r b v t
  linear_combination (norm := (field_simp; ring))
    v ^ 2 * (-3 * b ^ 2 * f1 t + 3 * f t * t * v ^ 2 - 2 * f1 t * ρ ^ 2) / (b ^ 2 * ρ ^ 5) * hs

theorem wronskian_scaling (hb : b ≠ 0) (f f1 h h1 : ℝ → ℝ) (t : ℝ) :
    g b v f f1 t * g1 b v h h1 t - g1 b v f f1 t * g b v h h1 t =
      (1 + v ^ 2 / b ^ 4) * (f t * h1 t - f1 t * h t) := by
  have hr := (r_pos (v := v) hb t).ne'
  have hs := r_sq (b := b) (v := v) t
  simp only [g, g1]
  set ρ := r b v t
  linear_combination (norm := (field_simp; ring))
    -(v ^ 2 * (f t * h1 t - f1 t * h t)) / (b ^ 4 * ρ ^ 2) * hs

#print axioms tangential_solution
#print axioms wronskian_scaling

end
end FCP.TangentialMode
