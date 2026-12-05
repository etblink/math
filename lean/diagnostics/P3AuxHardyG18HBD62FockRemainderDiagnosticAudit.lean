import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD62FockRemainderDiagnostic

/-! Independent literal original carrier consumer. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD62D2Independent
noncomputable section
open OAI.BFSSQuantum

theorem original_fock_identity_angle_derivative :
    HasDerivAt
      (fun t : ℝ => NormedSpace.exp ((t : ℂ) • (1 : Fermion 2 →L[ℂ] Fermion 2)))
      (1 : Fermion 2 →L[ℂ] Fermion 2) 0 :=
  FCP.BFSSP3AuxHardyG18HBD62D2.original_fock_exp_hasDerivAt_zero 1

#print axioms original_fock_identity_angle_derivative
end
end FCP.BFSSP3AuxHardyG18HBD62D2Independent
