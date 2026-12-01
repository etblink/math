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

private theorem exists_pair_components {D A B : Type*}
    (state : D → A) (output : D → B) (x : A) (y : B)
    (h : ∃ d, (state d, output d) = (x, y)) :
    ∃ d, state d = x ∧ output d = y := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, congrArg (fun q : A × B => q.1) hd, congrArg (fun q : A × B => q.2) hd⟩

set_option maxRecDepth 4096 in
theorem original_paired_native_hamiltonian_transport (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (u : (H₀).domain) :
    (∃ v : (H₀).domain,
      ((v : P₀) : FullL2 2) = pairedPlaneL2Action i t ((u : P₀) : FullL2 2) ∧
      ((H₀ v : P₀) : FullL2 2) = pairedPlaneL2Action i t ((H₀ u : P₀) : FullL2 2)) ∧
    (∃ v : (H₀).domain,
      ((v : P₀) : FullL2 2) = (pairedPlaneL2Action i t).symm ((u : P₀) : FullL2 2) ∧
      ((H₀ v : P₀) : FullL2 2) = (pairedPlaneL2Action i t).symm ((H₀ u : P₀) : FullL2 2)) := by
  let state (v : (H₀).domain) : FullL2 2 := ((v : P₀) : FullL2 2)
  let output (v : (H₀).domain) : FullL2 2 := ((H₀ v : P₀) : FullL2 2)
  constructor
  · exact exists_pair_components state output
      (pairedPlaneL2Action i t (state u)) (pairedPlaneL2Action i t (output u))
      (pairedPlanePushforward_nativeHamiltonian i hi t u)
  · exact exists_pair_components state output
      ((pairedPlaneL2Action i t).symm (state u)) ((pairedPlaneL2Action i t).symm (output u))
      (pairedPlanePullback_nativeHamiltonian i hi t u)

#print axioms original_paired_native_hamiltonian_transport
end
end FCP.BFSSP3AuxHardyG18HBD29Independent
