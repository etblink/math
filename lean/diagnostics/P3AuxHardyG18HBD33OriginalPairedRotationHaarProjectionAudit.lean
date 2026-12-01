import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD33PairedRotationHaarProjection

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD33Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator

theorem original_paired_haar_orthogonal_decomposition (v : FullL2 2) :
    (∀ g : PairedRotationGroup,
      pairedRotationL2 (g : RotationAmbient) (pairedRotationHaarProjection v) =
        pairedRotationHaarProjection v) ∧
      ∀ w : FullL2 2, (∀ g : PairedRotationGroup, pairedRotationL2 (g : RotationAmbient) w = w) →
        inner ℂ (v - pairedRotationHaarProjection v) w = 0 :=
  ⟨pairedRotationHaarProjection_mem_fixed v,
    fun w hw => pairedRotationHaarProjection_residual_orthogonal v w hw⟩

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

theorem original_paired_haar_commutes_with_hamiltonian (u : (H₀).domain) :
    ∃ v : (H₀).domain,
      ((v : P₀) : FullL2 2) = pairedRotationHaarProjection ((u : P₀) : FullL2 2) ∧
      ((H₀ v : P₀) : FullL2 2) = pairedRotationHaarProjection ((H₀ u : P₀) : FullL2 2) := by
  obtain ⟨v, hv⟩ := pairedRotationHaarProjection_physicalHamiltonian u
  exact ⟨v, congrArg (fun p : FullL2 2 × FullL2 2 => p.1) hv,
    congrArg (fun p : FullL2 2 × FullL2 2 => p.2) hv⟩

#print axioms original_paired_haar_orthogonal_decomposition
#print axioms original_paired_haar_commutes_with_hamiltonian
end
end FCP.BFSSP3AuxHardyG18HBD33Independent
