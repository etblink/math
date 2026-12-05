import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Basic

/-! G18HBD62-D1: isolate the generic real-angle scalar remainder.
No original Fock instance or restricted real algebra is installed. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD62D1
noncomputable section

theorem complex_exp_deriv_zero {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (K : A) :
    HasDerivAt (fun z : ℂ => NormedSpace.exp (z • K)) K 0 := by
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
    (hasDerivAt_exp_smul_const K (0 : ℂ))

#print axioms complex_exp_deriv_zero

theorem complex_exp_real_remainder {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (K : A) :
    Filter.Tendsto (fun t : ℝ => ‖t‖⁻¹ *
      ‖NormedSpace.exp ((t : ℂ) • K) -
        NormedSpace.exp ((0 : ℂ) • K) - (t : ℂ) • K‖)
      (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
  have h := hasDerivAt_iff_tendsto.mp (complex_exp_deriv_zero K)
  have hr : Filter.Tendsto (fun t : ℝ => (t : ℂ))
      (nhds (0 : ℝ)) (nhds (0 : ℂ)) := by
    have hc : ContinuousAt Complex.ofReal (0 : ℝ) :=
      Complex.continuous_ofReal.continuousAt
    simpa only [Complex.ofReal_zero] using hc.tendsto
  simpa [Function.comp_def] using h.comp hr

#print axioms complex_exp_real_remainder
end
end FCP.BFSSP3AuxHardyG18HBD62D1
