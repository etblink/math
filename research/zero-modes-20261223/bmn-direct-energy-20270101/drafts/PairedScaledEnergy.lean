import PairedDirectSourceEnergy
import GaugeDilationBinding

/-! UNCOMPILED literal all-positive-h composition. Only the input
is gauge invariant. The output of a charge is not assumed invariant. -/
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNDilation
open scoped BigOperators
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J

theorem paired_scaled_common_energy (h : ℝ) (hh : 0 < h)
    (f : pairedGaugeData.invariantCore)
    (w : SpinIndex → ℝ) (hw : ∑ a, w a^2 = 1) :
    ‖coreToL2 (scaledSourceCharge pairedAlgebraData h w f.val)‖^2 =
      scaledSourceForm pairedAlgebraData h f.val :=
  scaled_common_energy pairedAlgebraData
    (fun g => g ∈ pairedGaugeData.invariantCore)
    (gauge_dilate_iff pairedGaugeData)
    (fun g hg v hv => FCP.BMNDirect.paired_direct_coreForm ⟨g,hg⟩ v hv)
    h hh f.val f.prop w hw

#print axioms paired_scaled_common_energy
end FCP.BMNDilation
