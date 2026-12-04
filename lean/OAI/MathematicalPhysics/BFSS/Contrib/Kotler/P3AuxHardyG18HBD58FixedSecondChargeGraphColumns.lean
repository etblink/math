import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD34FixedSecondChargeSpinColumn
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD53SecondChargeJointApproximation

/-! The actual second-charge joint graph pairs and compact covariance of their inputs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD58
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A
open FCP.BFSSP3AuxHardyG18HBD21 FCP.BFSSP3AuxHardyG18HBD31
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34 FCP.BFSSP3AuxHardyG18HBD53
open scoped BigOperators Matrix.Norms.L2Operator

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

def pairedSecondChargeGraphColumn (u : (H₀).domain) (a : SpinIndex) : PairedGraphCarrier :=
  ((Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2),
    originalMinimalHilbertOutputEquiv (T₀ (pairedSecondChargeJointInput u a)))

set_option maxHeartbeats 600000 in
theorem pairedSecondChargeGraphColumn_mem (u : (H₀).domain) (a : SpinIndex) :
    pairedSecondChargeGraphColumn u a ∈ originalMinimalClosedGraph pairedAlgebraData pairedGaugeData :=
  source_column_point pairedAlgebraData pairedGaugeData (pairedSecondChargeJointInput u a)

theorem pairedSecondChargeGraphColumn_input_intertwines (u : (H₀).domain)
    (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2))
    (g : PairedRotationGroup) (a : SpinIndex) :
    pairedRotationAction g (pairedSecondChargeGraphColumn u a).1 =
      ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g : RotationAmbient) b a) : ℂ) •
        (pairedSecondChargeGraphColumn u b).1 :=
  pairedFixedHamiltonianChargeIntertwines u hu g a

#print axioms pairedSecondChargeGraphColumn_mem
#print axioms pairedSecondChargeGraphColumn_input_intertwines
end
end FCP.BFSSP3AuxHardyG18HBD58
