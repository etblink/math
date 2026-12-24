import SingletBoundStates
import SeedWitness
import diagnostics.BFSSFixed52GlobalAudit
import diagnostics.Fixed52ExchangeChunks.SeedKBinding

/-! LOCAL CANDIDATE, not qualified. Rotation-invariant bound states of the original Hamiltonian, without hypotheses.

`original_fixed52_nonzero_annihilation` (run 48645709860) and `originalSeed_actualGauge_fixed` supply the two invariance conditions of `Suitable`; `SeedWitness.seed_five` supplies the third.
A separate consumer: the statement uses upstream objects and the rotation average on `L²`. Nothing about zero energy, a gap, or the order of the eigenvalues. -/
set_option autoImplicit false

namespace FCP.NativeSinglets
noncomputable section
open Filter Topology OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSSU2PhysicalDomainL6H5E8BE

theorem seed_suitable : FCP.SingletWitness.Suitable FCP.BFSSFixed52Independent.originalFixed52Seed :=
  FCP.SeedWitness.suitable_of FCP.BFSSFixed52Independent.original_fixed52_nonzero_annihilation.2 FCP.BFSSFixed52SeedKBinding.originalSeed_actualGauge_fixed

/-- **Infinitely many rotation-invariant bound states with positive energies tending to infinity.** -/
theorem main_theorem : ∃ (Ψ : ℕ → (originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData).domain) (E : ℕ → ℝ),
    Orthonormal ℂ (fun j => ((Ψ j : pairedGaugeData.physicalSpace) : FullL2 2)) ∧ (∀ j, 0 < E j) ∧ Tendsto E atTop atTop ∧
    (∀ j, originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData (Ψ j) = (E j : ℂ) • (Ψ j : pairedGaugeData.physicalSpace)) ∧
    ∀ j, FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection ((Ψ j : pairedGaugeData.physicalSpace) : FullL2 2) = ((Ψ j : pairedGaugeData.physicalSpace) : FullL2 2) :=
  FCP.SingletBoundStates.main_theorem seed_suitable

#print axioms seed_suitable
#print axioms main_theorem
end
end FCP.NativeSinglets
