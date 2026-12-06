import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaAnchor
import diagnostics.BFSSFixed52PackedSeedAudit
import diagnostics.BFSSFixed52GaussianProfileAudit

/-! Bind the frozen seed and the Gaussian first jet on the original paired carriers. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedCarrier

attribute [local irreducible] pairedAlgebraData

theorem original_fixed52_yukawa_anchor_ne_zero :
    originalTrialK pairedAlgebraData 0 8 originalFixed52Seed ≠ 0 := by
  have coeff : packedAxisEight literalPackedSeed anchorMask = (-84 : ℂ) :=
    fixedSeed_packedAxisEight_readback literalPackedSeed (fun _ => rfl)
  have packed_ne : packedAxisEight literalPackedSeed ≠ 0 := by
    intro h
    have hz := congrArg (fun c : PackedCoordinates => c anchorMask) h
    change packedAxisEight literalPackedSeed anchorMask = 0 at hz
    rw [coeff] at hz
    exact (by norm_num : (-84 : ℂ) ≠ 0) hz
  have carrier_ne : packedCarrier (packedAxisEight literalPackedSeed) ≠ 0 := by
    intro h
    apply packed_ne
    apply packedCarrier.injective
    rw [h, map_zero]
  change ((originalTrialK pairedAlgebraData 0 8).restrictScalars ℝ)
      ((1 / Real.sqrt 8072064 : ℝ) • packedCarrier literalPackedSeed) ≠ 0
  rw [map_smul]
  change ((1 / Real.sqrt 8072064 : ℝ) •
    originalTrialK pairedAlgebraData 0 8 (packedCarrier literalPackedSeed)) ≠ 0
  rw [packedAxisEight_original]
  exact smul_ne_zero (ne_of_gt (by positivity : (0 : ℝ) < 1 / Real.sqrt 8072064))
    (smul_ne_zero Complex.I_ne_zero carrier_ne)

theorem original_fixed52_gaussian_first_jet_ne_zero :
    ∃ d : Fermion 2, d ≠ 0 ∧
      HasDerivAt (fun t : ℝ => originalGaussianTrial pairedAlgebraData originalFixed52Seed
        (t • anchorRay)) d 0 := by
  refine ⟨(firstJetCoefficient : ℝ) • ((1 / Real.sqrt 2 : ℝ) •
      originalTrialK pairedAlgebraData 0 8 originalFixed52Seed), ?_, ?_⟩
  · exact smul_ne_zero (by norm_num [firstJetCoefficient])
      (smul_ne_zero (ne_of_gt (by positivity : (0 : ℝ) < 1 / Real.sqrt 2))
        original_fixed52_yukawa_anchor_ne_zero)
  · simpa only [coreY_anchorRay] using
      original_gaussian_trial_hasDerivAt_zero originalFixed52Seed anchorRay

theorem original_fixed52_gaussian_trial_ne_zero :
    originalGaussianTrial pairedAlgebraData originalFixed52Seed ≠ 0 := by
  intro h
  obtain ⟨d, hd, hj⟩ := original_fixed52_gaussian_first_jet_ne_zero
  have hc : HasDerivAt (fun _ : ℝ => (0 : Fermion 2)) 0 0 := hasDerivAt_const 0 0
  rw [h] at hj
  exact hd (hj.unique hc)

#print axioms original_fixed52_yukawa_anchor_ne_zero
#print axioms original_fixed52_gaussian_first_jet_ne_zero
#print axioms original_fixed52_gaussian_trial_ne_zero
end
end FCP.BFSSFixed52Independent
