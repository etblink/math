import Fixed52End

/-! Uncompiled candidate. Bind the exact mass and energies of the same trial.
The premises are supplied by exactly the seven O5 roots in Fixed52End.
Expose the quotient for arbitrary positive regulator, without changing any donor. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.Fixed52ProjectionRatios
noncomputable section

open FCP.BFSSFixed52LiteralBoundary FCP.BFSSFixed52NativeLiteralMargin
open FCP.BFSSFixed52TrialMargin FCP.BFSSFixed52TrialContribs
open FCP.BFSSFixed52ScalarMargin FCP.BFSSFixed52WeightedIntegral
open FCP.BFSSFixed52WeightedTrial

local notation "seed" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "g" => gaussianCommonScale (((29 / 20 : ℚ)) : ℝ)

theorem mass_eq : literalMass = g * (Mq : ℝ) := by
  rw [literalMass_eq_lit, litMass_eq seed 1
    (fun _ hl _ hr x => FCP.MixedRecords.O5_mass_all hl hr x),
    one_mul, massLoc_eq]

theorem energy_eq : literalH = g * (Hq : ℝ) := by
  rw [literalH_eq_lit, litH_eq seed 1
    (fun _ hl _ hr x => FCP.MixedRecords.O5_mass_all hl hr x)
    (fun _ hl _ hr x => FCP.MixedRecords.O5_y_all hl hr x)
    (fun _ hl _ hr x => FCP.O5Angular.O5_tau_all hl hr x)
    (fun _ hl _ hr x j k => FCP.DirTables.O5_nu_all hl hr x j k),
    one_mul, HLoc_eq]

theorem radial_energy_eq : literalA = g * (Aq : ℝ) := by
  rw [literalA_eq_lit, litA_eq seed 1
    (fun _ hl _ hr x => FCP.MixedRecords.O5_mass_all hl hr x)
    (fun _ hl _ hr x => FCP.MixedRecords.O5_y_all hl hr x)
    (fun _ hl _ hr x => FCP.O5Angular.O5_tau_all hl hr x)
    (fun _ hl _ hr x j k => FCP.DirTables.O5_nu_all hl hr x j k)
    (fun _ hl _ hr x j k => FCP.DirTables.O5_t_all hl hr x j k)
    (fun _ hl _ hr x => FCP.O5Angular.O5_beta_all hl hr x)
    (fun _ hl _ hr x => FCP.DirTables.O5_v_all hl hr x),
    one_mul, auxLoc_eq]

private theorem cancel_scale (s a h m ε : ℝ) (hs : 0 < s) (hm : 0 < m) :
    (s * a + ε ^ 2 * (s * h)) / (s * m) = (a + ε ^ 2 * h) / m := by
  apply (div_eq_div_iff (mul_ne_zero (ne_of_gt hs) (ne_of_gt hm)) (ne_of_gt hm)).mpr
  ring

theorem normalized_energy_eq {ε : ℝ} (hε : 0 < ε) :
    ‖normalizedWeightedOutput hε‖ ^ 2 / 16 =
      ((Aq : ℝ) + ε ^ 2 * (Hq : ℝ)) / (Mq : ℝ) := by
  rw [normalized_weighted_energy_integral hε, radial_energy_eq, energy_eq, mass_eq]
  exact cancel_scale g (Aq : ℝ) (Hq : ℝ) (Mq : ℝ) ε
    (gaussian_common_scale_pos (by norm_num))
    (by exact_mod_cast (show (0 : ℚ) < Mq by unfold Mq; norm_num))

theorem quarter_floor :
    (1 / 225 : ℝ) < 1 - (66 / 25) *
      (((Aq : ℝ) + (1 / 4 : ℝ) ^ 2 * (Hq : ℝ)) / (Mq : ℝ)) := by
  have h : (1 / 225 : ℚ) < 1 - (66 / 25) * ((Aq + (1 / 4 : ℚ) ^ 2 * Hq) / Mq) := by
    decide +kernel
  exact_mod_cast h

theorem refined_floor :
    (1397 / 10000 : ℝ) < 1 - (5743 / 2500) *
      (((Aq : ℝ) + (1 / 64 : ℝ) ^ 2 * (Hq : ℝ)) / (Mq : ℝ)) := by
  have h : (1397 / 10000 : ℚ) < 1 - (5743 / 2500) * ((Aq + (1 / 64 : ℚ) ^ 2 * Hq) / Mq) := by
    decide +kernel
  exact_mod_cast h

theorem sharp_floor :
    (2773 / 20000 : ℝ) < 1 - (23 / 10) *
      (((Aq : ℝ) + (1 / 64 : ℝ) ^ 2 * (Hq : ℝ)) / (Mq : ℝ)) := by
  have h : (2773 / 20000 : ℚ) < 1 - (23 / 10) * ((Aq + (1 / 64 : ℚ) ^ 2 * Hq) / Mq) := by
    decide +kernel
  exact_mod_cast h

#print axioms mass_eq
#print axioms energy_eq
#print axioms radial_energy_eq
#print axioms normalized_energy_eq
#print axioms quarter_floor
#print axioms sharp_floor
#print axioms refined_floor

end
end FCP.Fixed52ProjectionRatios
