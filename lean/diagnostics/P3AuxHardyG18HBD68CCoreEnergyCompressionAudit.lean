import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68CCoreEnergyCompression

/-! Read back the regulated Hardy inequality on each original invariant smooth core column. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD68CIndependent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD35 FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD68C
open scoped BigOperators

private theorem expose_normalized_charge_sum {N : ℕ} (M : AlgebraData N) (f : SmoothCore N)
    {mass C : ℝ} (h : mass ≤ C * M.coreForm f) :
    mass ≤ C * ((1 / 16 : ℝ) * ∑ b : SpinIndex, ‖coreToL2 (M.charge b f)‖ ^ 2) :=
  h

attribute [local irreducible] pairedAlgebraData pairedGaugeData originalReciprocalFullL2CLM

theorem original_invariant_column_regulatedHardy {ε : ℝ} (hε : 0 < ε)
    (φ : SpinIndex → pairedGaugeData.invariantCore)
    (hc : PairedSmoothColumnIntertwines (fun b => (φ b).val)) (a : SpinIndex) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 (φ a).val)‖ ^ 2 ≤
      regulatedHardyConstant *
        ((1 / 16 : ℝ) * ∑ b : SpinIndex, ‖coreToL2 (pairedAlgebraData.charge b (φ a).val)‖ ^ 2) :=
  expose_normalized_charge_sum pairedAlgebraData (φ a).val
    (pairedSmoothColumn_regulatedHardy hε (fun b => (φ b).val) hc a)

#print axioms original_invariant_column_regulatedHardy
end
end FCP.BFSSP3AuxHardyG18HBD68CIndependent
