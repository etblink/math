import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD62ScalarRemainderDiagnostic

/-! Independently consume the generic scalar-limit interface at the complex carrier.
Not a qualification of the original Fock endpoint. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD62D1Independent
noncomputable section

theorem complex_scalar_remainder_control (K : ℂ) :
    Filter.Tendsto (fun t : ℝ => ‖t‖⁻¹ *
      ‖NormedSpace.exp ((t : ℂ) • K) -
        NormedSpace.exp ((0 : ℂ) • K) - (t : ℂ) • K‖)
      (nhds (0 : ℝ)) (nhds (0 : ℝ)) :=
  FCP.BFSSP3AuxHardyG18HBD62D1.complex_exp_real_remainder K

#print axioms complex_scalar_remainder_control
end
end FCP.BFSSP3AuxHardyG18HBD62D1Independent
