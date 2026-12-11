import diagnostics.BFSSFixed52HaarBridge
import diagnostics.BFSSFixed52ExponentialAudit

/-! Unconditional normalized trial Haar fixedness, consuming the actual AK theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18HBD33

attribute [local irreducible] normalizedFixed52HilbertTrial

theorem original_fixed52_core_rotation_covariant :
    OriginalFixed52CoreRotationCovariant :=
  original_fixed52_core_covariance_of_seed_fixed original_fixed52_planeUnitary_fixed

#print axioms original_fixed52_core_rotation_covariant

theorem normalized_fixed52_haar_fixed :
    pairedRotationHaarProjection normalizedFixed52HilbertTrial = normalizedFixed52HilbertTrial :=
  normalized_fixed52_haar_of_core_covariance original_fixed52_core_rotation_covariant

#print axioms normalized_fixed52_haar_fixed

theorem normalized_fixed52_unit_haar_fixed :
    ‖normalizedFixed52HilbertTrial‖ = 1 ∧
      pairedRotationHaarProjection normalizedFixed52HilbertTrial = normalizedFixed52HilbertTrial :=
  ⟨normalized_fixed52_hilbert_trial_norm, normalized_fixed52_haar_fixed⟩

#print axioms normalized_fixed52_unit_haar_fixed

end
end FCP.BFSSFixed52Independent
