import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD39RegulatedChargeTauBound
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD43RegulatedMomentFromTurns
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD46SmoothColumnTurns

/-! Match the regulated ninth-axis identity to the literal smooth-core Hardy premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD59
noncomputable section
open OAI.BFSSQuantum MeasureTheory
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18C
open FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD43 FCP.BFSSP3AuxHardyG18HBD46
open scoped BigOperators

set_option maxHeartbeats 600000 in
/-- Every literal smooth-core linear combination satisfies the moment used by the tau estimate. -/
theorem originalRegulatedNinthAxisMoment_smoothColumn_sum {ε : ℝ} (hε : 0 < ε)
    (η : SpinIndex → SmoothCore 2) (hc : PairedSmoothColumnIntertwines η)
    (v : SpinIndex → ℂ) :
    OriginalRegulatedNinthAxisMoment ε (∑ a : SpinIndex, v a • η a) := by
  let f : SmoothCore 2 := ∑ a : SpinIndex, v a • η a
  have hvalue (X : Boson 2) : f X = momentColumn (fun a Y => η a Y) v X := by
    let ev : SmoothCore 2 →ₗ[ℂ] Fermion 2 :=
      { toFun := fun h => h X, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    calc
      f X = ∑ a : SpinIndex, ev (v a • η a) :=
        map_sum ev (fun a : SpinIndex => v a • η a) Finset.univ
      _ = momentColumn (fun a Y => η a Y) v X := by
        unfold momentColumn
        exact Finset.sum_congr rfl fun a _ => map_smul ev (v a) (η a)
  have hm := originalRegulatedNinthMoment_of_turns pairedAlgebraData hε η v
    (pairedSmoothColumn_half_turn η hc) (pairedSmoothColumn_quarter_turn η hc)
  change OriginalRegulatedNinthAxisMoment ε f
  unfold OriginalRegulatedNinthAxisMoment
  simpa only [axisSquare, ← hvalue] using hm

theorem originalRegulatedNinthAxisMoment_smoothColumn {ε : ℝ} (hε : 0 < ε)
    (η : SpinIndex → SmoothCore 2) (hc : PairedSmoothColumnIntertwines η) (a : SpinIndex) :
    OriginalRegulatedNinthAxisMoment ε (η a) := by
  let v : SpinIndex → ℂ := fun b => if b = a then 1 else 0
  have hsum : (∑ b : SpinIndex, v b • η b) = η a := by
    simp [v, ite_smul]
  rw [← hsum]
  exact originalRegulatedNinthAxisMoment_smoothColumn_sum hε η hc v

#print axioms originalRegulatedNinthAxisMoment_smoothColumn_sum
#print axioms originalRegulatedNinthAxisMoment_smoothColumn
end
end FCP.BFSSP3AuxHardyG18HBD59
