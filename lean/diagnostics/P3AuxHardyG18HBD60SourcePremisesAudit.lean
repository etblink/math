import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60SourcePremises

/-! The paired smooth-core mass plus cutoff is complex integrable. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60SourcePremisesIndependent
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD41
open FCP.BFSSP3AuxHardyG18HBD60SourcePremises

theorem original_paired_mass_cutoff_integrable {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 =>
      ((2 * (regulatedHardyWeight ε x * ‖f x‖ ^ 2) : ℝ) : ℂ) +
        inner ℂ (f x) (originalRegulatedCutoffCorrectionValue pairedAlgebraData ε f x)) := by
  have hm : Integrable (fun x : Boson 2 =>
      ((2 * (regulatedHardyWeight ε x * ‖f x‖ ^ 2) : ℝ) : ℂ)) :=
    ((originalRegulatedMass_integrable hε f).const_mul (2 : ℝ)).ofReal
  have hc : Integrable (fun x : Boson 2 =>
      inner ℂ (f x) (originalRegulatedCutoffCorrectionValue pairedAlgebraData ε f x)) :=
    originalRegulatedCutoff_inner_integrable pairedAlgebraData hε f
  exact hm.add hc

#print axioms original_paired_mass_cutoff_integrable
end
end FCP.BFSSP3AuxHardyG18HBD60SourcePremisesIndependent
