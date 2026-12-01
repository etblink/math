import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD34FixedSecondChargeSpinColumn

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD34Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A FCP.BFSSRD1B
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34
open scoped BigOperators Matrix.Norms.L2Operator

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

theorem original_fixed_hamiltonian_second_charge_spin_column
    (u : (H₀).domain)
    (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2))
    (a : SpinIndex) :
    ∃ w : (Q₀ a).domain,
      (w : P₀) = Q₀ a (pairedIndividualInput a (X₀ u)) ∧
      Q₀ a w = H₀ u ∧
      ∀ g : PairedRotationGroup,
        pairedRotationAction g ((w : P₀) : FullL2 2) =
          ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g : RotationAmbient) b a) : ℂ) •
            (Q₀ b (pairedIndividualInput b (X₀ u)) : FullL2 2) := by
  obtain ⟨w, hw, hout⟩ := paired_charge_square_output a u
  refine ⟨w, hw, hout, fun g => ?_⟩
  have hstate := congrArg (fun p : P₀ => (p : FullL2 2)) hw
  rw [hstate]
  exact pairedFixedHamiltonianChargeIntertwines u hu g a

#print axioms original_fixed_hamiltonian_second_charge_spin_column
end
end FCP.BFSSP3AuxHardyG18HBD34Independent
