import BMNRealGram
import Mathlib.Tactic.FieldSimp

/-! Algebraic dilation consumer. The homogeneity laws and isometry of
the literal smooth-core pullback remain source analytic premises. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BMNOdd
variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Kinetic degree +1, potential degree -2, mass degree -1 under
conjugation by the unitary scaling. h=s^3 and the rescaled mass is m/s². -/
theorem massive_dilation (U K P L : V →ₗ[ℂ] V) (s m : ℝ) (hs : s ≠ 0)
    (hK : ∀ f, K (U f) = (s : ℂ) • U (K f))
    (hP : ∀ f, P (U f) = ((1 / s^2 : ℝ) : ℂ) • U (P f))
    (hL : ∀ f, L (U f) = ((1 / s : ℝ) : ℂ) • U (L f)) (f : V) :
    K (U f) + ((s^3 : ℝ) : ℂ) • P (U f) + (m : ℂ) • L (U f) =
      (s : ℂ) • U (K f + P f + ((m / s^2 : ℝ) : ℂ) • L f) := by
  simp only [hK, hP, hL, map_add, map_smul, smul_add, smul_smul, ← Complex.ofReal_mul]
  have hp : s^3 * (1 / s^2) = s := by field_simp
  have hm : m * (1/s) = s * (m/s^2) := by field_simp
  rw [hp, hm]

theorem massless_dilation_energy (U K P : V →ₗ[ℂ] V) (I : V →ₗ[ℂ] E)
    (s : ℝ) (hs : s ≠ 0)
    (hK : ∀ f, K (U f) = (s : ℂ) • U (K f))
    (hP : ∀ f, P (U f) = ((1 / s^2 : ℝ) : ℂ) • U (P f))
    (hI : ∀ f, ‖I (U f)‖ = ‖I f‖) (f : V) :
    ‖I (K (U f) + ((s^3 : ℝ) : ℂ) • P (U f))‖ ^ 2 =
      s^2 * ‖I (K f + P f)‖ ^ 2 := by
  have h := massive_dilation U K P 0 s 0 hs hK hP (fun _ => by simp) f
  simp only [LinearMap.zero_apply, Complex.ofReal_zero, smul_zero, add_zero] at h
  rw [h, map_smul, norm_smul, mul_pow, hI, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end FCP.BMNOdd
#print axioms FCP.BMNOdd.massive_dilation
#print axioms FCP.BMNOdd.massless_dilation_energy
