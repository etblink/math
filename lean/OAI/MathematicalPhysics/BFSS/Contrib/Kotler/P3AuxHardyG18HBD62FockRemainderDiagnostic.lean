import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD62ScalarRemainderDiagnostic
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2BFSSPhysicalDomainS1V52L9E5B0OriginalFockRealComplexOperatorScalarBridgeProbe

/-! G18HBD62 D2: specialize the qualified scalar limit to the original
Fermion 2 operator carrier, independently of planeK and compact covariance. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD62D2
noncomputable section
open OAI.BFSSQuantum

abbrev Op := Fermion 2 →L[ℂ] Fermion 2

private theorem completeOp (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] :
    CompleteSpace (H →L[ℂ] H) :=
  ContinuousLinearMap.instCompleteSpace

private theorem euclideanOp_complete (n : ℕ) :
    CompleteSpace (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  let : CompleteSpace (EuclideanSpace ℂ (Fin n)) :=
    PiLp.completeSpace 2 (fun _ : Fin n => ℂ)
  exact completeOp (EuclideanSpace ℂ (Fin n))

theorem original_fock_complex_remainder (K : Op) :
    Filter.Tendsto (fun t : ℝ => ‖t‖⁻¹ *
      ‖NormedSpace.exp ((t : ℂ) • K) -
        NormedSpace.exp ((0 : ℂ) • K) - (t : ℂ) • K‖)
      (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
  let : CompleteSpace Op := euclideanOp_complete (2 ^ (8 * colorDim 2))
  exact FCP.BFSSP3AuxHardyG18HBD62D1.complex_exp_real_remainder K

#print axioms original_fock_complex_remainder

set_option backward.isDefEq.respectTransparency false in
theorem original_fock_exp_hasDerivAt_zero (K : Op) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • K)) K 0 := by
  apply hasDerivAt_iff_tendsto.mpr
  simp only [sub_zero,
    FCP.BFSSS1V52L9E5B0.originalFockOperator_real_smul_eq_complex_smul,
    Complex.ofReal_zero]
  exact original_fock_complex_remainder K

#print axioms original_fock_exp_hasDerivAt_zero
end
end FCP.BFSSP3AuxHardyG18HBD62D2
