import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD29PairedHamiltonianTransport

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD29Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD29

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

set_option maxRecDepth 4096 in
theorem original_paired_native_hamiltonian_transport (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (u : (H₀).domain) :
    (∃ v : (H₀).domain,
      ((v : P₀) : FullL2 2) = pairedPlaneL2Action i t ((u : P₀) : FullL2 2) ∧
      ((H₀ v : P₀) : FullL2 2) = pairedPlaneL2Action i t ((H₀ u : P₀) : FullL2 2)) ∧
    (∃ v : (H₀).domain,
      ((v : P₀) : FullL2 2) = (pairedPlaneL2Action i t).symm ((u : P₀) : FullL2 2) ∧
      ((H₀ v : P₀) : FullL2 2) = (pairedPlaneL2Action i t).symm ((H₀ u : P₀) : FullL2 2)) := by
  obtain ⟨v, hv⟩ := pairedPlanePushforward_nativeHamiltonian i hi t u
  obtain ⟨w, hw⟩ := pairedPlanePullback_nativeHamiltonian i hi t u
  exact ⟨⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩,
    ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩⟩

#print axioms original_paired_native_hamiltonian_transport
end
end FCP.BFSSP3AuxHardyG18HBD29Independent
