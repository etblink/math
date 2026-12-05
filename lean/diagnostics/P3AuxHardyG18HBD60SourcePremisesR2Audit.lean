import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60SourcePremises

/-! Consume each source premise independently, without a composite complex coercion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60SourcePremisesR2Independent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD41
open FCP.BFSSP3AuxHardyG18HBD60SourcePremises

theorem original_paired_cutoff_integrable {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 =>
      inner ℂ (f x) (originalRegulatedCutoffCorrectionValue pairedAlgebraData ε f x)) :=
  originalRegulatedCutoff_inner_integrable pairedAlgebraData hε f

#print axioms original_paired_cutoff_integrable

theorem original_fixed_regulated_mass_integrable (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 =>
      regulatedHardyWeight (1 / 4 : ℝ) x * ‖f x‖ ^ 2) :=
  originalRegulatedMass_integrable (by norm_num : (0 : ℝ) < (1 / 4 : ℝ)) f

#print axioms original_fixed_regulated_mass_integrable
end
end FCP.BFSSP3AuxHardyG18HBD60SourcePremisesR2Independent
