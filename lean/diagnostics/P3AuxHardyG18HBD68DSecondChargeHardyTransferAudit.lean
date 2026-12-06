import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68DSecondChargeHardyTransfer
import diagnostics.P3AuxHardyG18HBD58OriginalFixedSecondChargeSmoothColumnsAudit

/-! Bind the regulated graph estimate to RD1B's original second-charge input on the Haar-fixed domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD68DIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A FCP.BFSSRD1B
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD35
open FCP.BFSSP3AuxHardyG18HBD58Independent FCP.BFSSP3AuxHardyG18HBD68D

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

private theorem submodule_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Submodule ℂ E) (R : E → E) (C : ℝ) {x x' y y' : P}
    (hx : x' = x) (hy : y' = y)
    (h : ‖R (x : E)‖ ^ 2 ≤ C * ‖(y : E)‖ ^ 2) :
    ‖R (x' : E)‖ ^ 2 ≤ C * ‖y'‖ ^ 2 := by
  rw [hx, hy]
  exact h

attribute [local irreducible] pairedAlgebraData pairedGaugeData originalReciprocalFullL2CLM

theorem original_fixed_second_charge_regulatedHardy {ε : ℝ} (hε : 0 < ε)
    (u : (H₀).domain)
    (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2))
    (a : SpinIndex) (w : (Q₀ a).domain)
    (hw : (w : P₀) = Q₀ a (pairedIndividualInput a (X₀ u))) :
    ‖originalReciprocalFullL2CLM hε ((w : P₀) : FullL2 2)‖ ^ 2 ≤
      regulatedHardyConstant * ‖Q₀ a w‖ ^ 2 := by
  let x : P₀ := Q₀ a (pairedIndividualInput a (X₀ u))
  let y : P₀ := H₀ u
  have hxy : ‖originalReciprocalFullL2CLM hε (x : FullL2 2)‖ ^ 2 ≤
      regulatedHardyConstant * ‖(y : FullL2 2)‖ ^ 2 := by
    apply pairedRegulatedHardy_of_covariant_core_near hε a
    intro δ hδ
    obtain ⟨φ, _, _, hc, hin, _, hdiag⟩ :=
      original_fixed_second_charge_smooth_covariant_graph_near u hu hδ
    exact ⟨φ, hc, hin a, hdiag a⟩
  obtain ⟨z, hz, hzout⟩ := paired_charge_square_output a u
  have heq : w = z := Subtype.ext (hw.trans hz.symm)
  have hout : Q₀ a w = y := (congrArg (fun v : (Q₀ a).domain => Q₀ a v) heq).trans hzout
  exact submodule_bound P₀ (originalReciprocalFullL2CLM hε) regulatedHardyConstant hw hout hxy

#print axioms original_fixed_second_charge_regulatedHardy
end
end FCP.BFSSP3AuxHardyG18HBD68DIndependent
