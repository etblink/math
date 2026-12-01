import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD30PairedHamiltonianAveraging

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD30Independent
noncomputable section
open OAI.BFSSQuantum MeasureTheory Set
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxHardyG18HBD30

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

private theorem exists_pair_components {D A B : Type*}
    (state : D → A) (output : D → B) (x : A) (y : B)
    (h : ∃ d, (state d, output d) = (x, y)) :
    ∃ d, state d = x ∧ output d = y := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, congrArg (fun q : A × B => q.1) hd, congrArg (fun q : A × B => q.2) hd⟩

set_option maxRecDepth 4096 in
theorem original_paired_native_hamiltonian_average {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] (W : K → FullL2 2 → FullL2 2)
    (u : (H₀).domain)
    (hx : Continuous (fun g => W g ((u : P₀) : FullL2 2)))
    (hy : Continuous (fun g => W g ((H₀ u : P₀) : FullL2 2)))
    (hlim : ∀ g, (W g ((u : P₀) : FullL2 2), W g ((H₀ u : P₀) : FullL2 2)) ∈
      closure (Set.range fun w : List PairedPlaneStep =>
        (pairedPlaneWordAction w ((u : P₀) : FullL2 2),
          pairedPlaneWordAction w ((H₀ u : P₀) : FullL2 2)))) :
    ∃ v : (H₀).domain,
      ((v : P₀) : FullL2 2) = (∫ g, W g ((u : P₀) : FullL2 2) ∂μ) ∧
      ((H₀ v : P₀) : FullL2 2) = (∫ g, W g ((H₀ u : P₀) : FullL2 2) ∂μ) := by
  let state (v : (H₀).domain) : FullL2 2 := ((v : P₀) : FullL2 2)
  let output (v : (H₀).domain) : FullL2 2 := ((H₀ v : P₀) : FullL2 2)
  exact exists_pair_components state output
    (∫ g, W g (state u) ∂μ) (∫ g, W g (output u) ∂μ)
    (pairedHamiltonian_average_of_word_limits μ W u hx hy hlim)

#print axioms original_paired_native_hamiltonian_average
end
end FCP.BFSSP3AuxHardyG18HBD30Independent
