import Mathlib
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNCircle
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem fixed_generators (U V : ℝ → E) (a b : E)
    (hU : HasDerivAt U ((-Complex.I) • a) 0)
    (hV : HasDerivAt V ((-Complex.I) • b) 0)
    (h : ∀ t, U t = V t) : a = b := by
  rw [funext h] at hU
  exact (smul_right_injective E (neg_ne_zero.mpr Complex.I_ne_zero)) (hU.unique hV)

theorem orbit_derivative (U : ℝ → E) (a f : E) (k : ℝ)
    (hU : HasDerivAt U ((-Complex.I) • a) 0)
    (h : ∀ t, U t = Complex.exp ((-Complex.I * (k : ℂ)) * (t : ℂ)) • f) :
    a = (k : ℂ) • f := by
  apply fixed_generators U (fun t : ℝ => Complex.exp ((-Complex.I * (k : ℂ)) * (t : ℂ)) • f) a _ hU _ h
  have hd := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul (-Complex.I * (k : ℂ))).cexp
  simpa only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one, smul_smul]
    using hd.smul_const f

/-- Continuity in graph norm follows from norm invariance and testing
against the initial vector. Only continuity at the identity is required. -/
theorem graph_orbit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ℝ → H) (h : ∀ t, ‖v t‖ = ‖v 0‖)
    (hw : Tendsto (fun t => (inner ℂ (v t) (v 0)).re) (𝓝 0) (𝓝 (‖v 0‖ ^ 2))) :
    ContinuousAt v 0 := by
  have hsq : Tendsto (fun t => ‖v t - v 0‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have hl := (tendsto_const_nhds (x := ‖v 0‖ ^ 2 + ‖v 0‖ ^ 2)).sub
      (hw.const_mul 2)
    rw [show ‖v 0‖ ^ 2 + ‖v 0‖ ^ 2 - 2 * ‖v 0‖ ^ 2 = 0 by ring] at hl
    exact hl.congr fun t => by
      rw [@norm_sub_sq ℂ _ _ _ _ (v t) (v 0), h t]
      change _ = _ - 2 * (inner ℂ (v t) (v 0)).re + _
      ring
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
end FCP.BMNCircle
#print axioms FCP.BMNCircle.fixed_generators
#print axioms FCP.BMNCircle.orbit_derivative
#print axioms FCP.BMNCircle.graph_orbit
