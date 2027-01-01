import DirectSourceEnergy
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQG0LiteralPhysicalSquare

/-! Direct binder to the exact raw G0 theorem. UNCOMPILED until the
223-module dependency cone has been rebuilt and checked. -/
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNDirect
open scoped BigOperators
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6G2 FCP.BFSSSU2PhysicalDomainL6G3

theorem paired_direct_coreForm (f : pairedGaugeData.invariantCore)
    (w : SpinIndex → ℝ) (hw : ∑ a, w a ^ 2 = 1) :
    ‖coreToL2 (sourceAllSpinorCharge pairedAlgebraData w f.val)‖ ^ 2 =
      pairedAlgebraData.coreForm f.val := by
  apply direct_coreForm pairedAlgebraData w hw f.val
  intro z hz x
  exact FCP.BFSSCSQG0Literal.physicalSquareDifference w z hz f x

#print axioms paired_direct_coreForm
end FCP.BMNDirect
