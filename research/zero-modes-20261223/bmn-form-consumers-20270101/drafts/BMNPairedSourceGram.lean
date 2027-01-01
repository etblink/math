import BMNSourceGram
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQE0OriginalCoreEnergy
import MixedAnticommutators

/-! UNREPLAYED consumer. This file is intentionally excluded from the
verified module list. The two donor statements were read from the pinned
parent, but their project dependency closure is not built here. -/
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNOdd
open scoped BigOperators
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2PhysicalDomainL6G3
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J

theorem paired_common_coreForm (f : pairedGaugeData.invariantCore)
    (w : SpinIndex → ℝ) (hw : ∑ a, w a ^ 2 = 1) :
    ‖coreToL2 (sourceAllSpinorCharge pairedAlgebraData w f.val)‖ ^ 2 =
      pairedAlgebraData.coreForm f.val :=
  source_common_coreForm pairedAlgebraData f.val w hw
    (fun a b => FCP.BFSSCSQE0.basisSquareCore a b f)
    (fun a b hab => FCP.MixedAnticommutators.mixed_anticommutator hab f)

#print axioms paired_common_coreForm
end FCP.BMNOdd
