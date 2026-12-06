import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52HilbertMass
import diagnostics.BFSSFixed52YukawaAnchorAudit

/-! Place the exact normalized-seed trial into the original full Hilbert space and normalize it. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A MeasureTheory
open scoped MeasureTheory

attribute [local irreducible] pairedAlgebraData

def originalFixed52HilbertTrial : FullL2 2 :=
  (originalGaussianTrial_memLp pairedAlgebraData originalFixed52Seed).toLp
    (originalGaussianTrial pairedAlgebraData originalFixed52Seed)

theorem original_fixed52_hilbert_representative :
    (originalFixed52HilbertTrial : Boson 2 → Fermion 2) =ᵐ[volume]
      originalGaussianTrial pairedAlgebraData originalFixed52Seed :=
  (originalGaussianTrial_memLp pairedAlgebraData originalFixed52Seed).coeFn_toLp

theorem original_fixed52_hilbert_mass_pos : 0 < ‖originalFixed52HilbertTrial‖ ^ 2 := by
  have hn : originalFixed52HilbertTrial ≠ 0 := by
    intro h
    have rep := original_fixed52_hilbert_representative
    rw [h] at rep
    have hAE := rep.symm.trans (Lp.coeFn_zero (Fermion 2) 2 (volume : Measure (Boson 2)))
    exact original_fixed52_gaussian_trial_ne_zero
      ((originalGaussianTrial_continuous pairedAlgebraData originalFixed52Seed).ae_eq_iff_eq
        volume continuous_zero |>.mp hAE)
  exact pow_pos (norm_pos_iff.mpr hn) 2

def normalizedFixed52HilbertTrial : FullL2 2 :=
  ‖originalFixed52HilbertTrial‖⁻¹ • originalFixed52HilbertTrial

theorem normalized_fixed52_hilbert_trial_norm : ‖normalizedFixed52HilbertTrial‖ = 1 := by
  have h : ‖originalFixed52HilbertTrial‖ ≠ 0 := by
    intro hz
    have hp := original_fixed52_hilbert_mass_pos
    rw [hz] at hp
    norm_num at hp
  rw [normalizedFixed52HilbertTrial, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ h]

#print axioms original_fixed52_hilbert_representative
#print axioms original_fixed52_hilbert_mass_pos
#print axioms normalized_fixed52_hilbert_trial_norm

end
end FCP.BFSSFixed52Independent
