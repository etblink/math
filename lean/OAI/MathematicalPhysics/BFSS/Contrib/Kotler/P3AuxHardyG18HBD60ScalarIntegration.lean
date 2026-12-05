import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Standalone scalar transport, extracted from the Integral R3 helper. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60ScalarIntegration
noncomputable section
open MeasureTheory

theorem integrate_diagonal_of_pointwise {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (t c : X → ℂ) (m : X → ℝ) (A : ℝ)
    (hpoint : ∀ x, t x = ((2 * m x : ℝ) : ℂ) + c x)
    (hm : Integrable m μ) (hc : Integrable c μ) (hA : (∫ x, m x ∂μ) = A) :
    (∫ x, t x ∂μ).re = 2 * A + (∫ x, c x ∂μ).re := by
  let mass : X → ℝ := fun x => 2 * m x
  let massC : X → ℂ := fun x => (mass x : ℂ)
  have hmassC : Integrable massC μ := (hm.const_mul (2 : ℝ)).ofReal
  have hsplit : (∫ x, massC x + c x ∂μ) =
      (∫ x, massC x ∂μ) + ∫ x, c x ∂μ :=
    integral_add hmassC hc
  have hint : (∫ x, t x ∂μ) = ∫ x, massC x + c x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hpoint)
  have hcast : (∫ x, massC x ∂μ) = Complex.ofReal (∫ x, mass x ∂μ) :=
    integral_complex_ofReal (μ := μ) (f := mass)
  have hreal : (∫ x, massC x ∂μ).re = 2 * A := by
    calc
      _ = (Complex.ofReal (∫ x, mass x ∂μ)).re := congrArg Complex.re hcast
      _ = (∫ x, mass x ∂μ) := Complex.ofReal_re _
      _ = 2 * (∫ x, m x ∂μ) := integral_const_mul (2 : ℝ) m
      _ = _ := congrArg (fun b : ℝ => 2 * b) hA
  calc
    _ = ((∫ x, massC x ∂μ) + ∫ x, c x ∂μ).re := congrArg Complex.re (hint.trans hsplit)
    _ = (∫ x, massC x ∂μ).re + (∫ x, c x ∂μ).re := Complex.add_re _ _
    _ = _ := congrArg (fun b : ℝ => b + (∫ x, c x ∂μ).re) hreal


#print axioms integrate_diagonal_of_pointwise
end
end FCP.BFSSP3AuxHardyG18HBD60ScalarIntegration
