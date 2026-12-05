import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60ScalarIntegration

/-! Independently consume the scalar integration identity in residual form. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD60ScalarIntegrationIndependent
noncomputable section
open MeasureTheory
open FCP.BFSSP3AuxHardyG18HBD60ScalarIntegration

theorem integrated_cutoff_sub_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (t c : X → ℂ) (m : X → ℝ) (A : ℝ)
    (hpoint : ∀ x, t x = ((2 * m x : ℝ) : ℂ) + c x)
    (hm : Integrable m μ) (hc : Integrable c μ) (hA : (∫ x, m x ∂μ) = A) :
    (∫ x, t x ∂μ).re - (∫ x, c x ∂μ).re = 2 * A :=
  sub_eq_iff_eq_add.mpr (integrate_diagonal_of_pointwise μ t c m A hpoint hm hc hA)

#print axioms integrated_cutoff_sub_eq
end
end FCP.BFSSP3AuxHardyG18HBD60ScalarIntegrationIndependent
