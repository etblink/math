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

private theorem pair_components {A B : Type*} {p q : A × B} (h : p = q) :
    p.1 = q.1 ∧ p.2 = q.2 :=
  ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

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
  have hvParts := pair_components hv
  have hwParts := pair_components hw
  exact ⟨⟨v, hvParts⟩, ⟨w, hwParts⟩⟩

#print axioms original_paired_native_hamiltonian_transport
end
end FCP.BFSSP3AuxHardyG18HBD29Independent
