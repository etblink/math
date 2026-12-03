import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD47SpinColumnHaarAverage

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD47Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A FCP.BFSSRD1B
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34
open FCP.BFSSP3AuxHardyG18HBD47
open scoped Matrix.Norms.L2Operator

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

theorem original_paired_second_charge_average_eq_self
    (u : (H₀).domain)
    (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2))
    (a : SpinIndex) :
    pairedSpinColumnAverage (fun b => (Q₀ b (pairedIndividualInput b (X₀ u)) : FullL2 2)) a =
      (Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2) :=
  pairedSpinColumnAverage_eq_self
    (fun b => (Q₀ b (pairedIndividualInput b (X₀ u)) : FullL2 2))
    (pairedFixedHamiltonianChargeIntertwines u hu) a

#print axioms original_paired_second_charge_average_eq_self
end
end FCP.BFSSP3AuxHardyG18HBD47Independent
