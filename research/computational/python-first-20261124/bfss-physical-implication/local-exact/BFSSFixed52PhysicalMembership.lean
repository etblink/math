import diagnostics.Fixed52ExchangeChunks.ProfileBinding
import diagnostics.BFSSFixed52GaugeScalarsAudit

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52PhysicalMembership
noncomputable section

open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSFixed52
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSFixed52Independent
open FCP.BFSSFixed52ActualCoreBinding FCP.BFSSFixed52ProfileBinding

theorem trial_transport {E V : Type*} [AddCommMonoid V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (s u : E → ℝ) (core : Family → ℕ → E → V)
    (profile : ℚ × ℚ → E → ℝ) (X Y : E)
    (hs : s Y = s X) (hu : u Y = u X)
    (hp : ∀ w, profile w Y = profile w X)
    (hc : ∀ f p, T (core f p X) = core f p Y) :
    T (trial s u core profile X) = trial s u core profile Y := by
  unfold trial
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, rowPolynomial, map_smul, hs, hu, hp, hc]

attribute [local irreducible] pairedAlgebraData originalFixed52HilbertTrial normalizedFixed52HilbertTrial

theorem originalGaussianTrial_actualGauge (g : GaugeGroup 2) (X : Boson 2) :
    originalGaussianTrial pairedAlgebraData originalFixed52Seed (pairedGaugeData.boson g X) =
      pairedGaugeData.fermion g (originalGaussianTrial pairedAlgebraData originalFixed52Seed X) := by
  let T : Fermion 2 →ₗ[ℝ] Fermion 2 :=
    (pairedGaugeData.fermion g).toLinearEquiv.toLinearMap.restrictScalars ℝ
  have hs := actualColor_scalar_invariants g X
  have h := trial_transport T (invariantS ∘ trialCoordinates) (invariantU ∘ trialCoordinates)
    (originalTrialCore pairedAlgebraData originalFixed52Seed) gaussianProfile
    X (pairedGaugeData.boson g X) hs.1 hs.2
    (fun w => gaussianProfile_actualGauge g X w)
    (fun f p => originalSeedCore_actualGauge_forward g f p X)
  exact h.symm

theorem original_fixed52_gauge_equivariant : OriginalFixed52GaugeEquivariant :=
  originalGaussianTrial_actualGauge

theorem original_fixed52_physical :
    originalFixed52HilbertTrial ∈ pairedGaugeData.physicalSpace :=
  original_fixed52_physical_of_gauge original_fixed52_gauge_equivariant

theorem normalized_fixed52_physical :
    normalizedFixed52HilbertTrial ∈ pairedGaugeData.physicalSpace :=
  normalized_fixed52_physical_of_gauge original_fixed52_gauge_equivariant

theorem normalized_fixed52_physical_unit :
    normalizedFixed52HilbertTrial ∈ pairedGaugeData.physicalSpace ∧
      ‖normalizedFixed52HilbertTrial‖ = 1 :=
  ⟨normalized_fixed52_physical, normalized_fixed52_hilbert_trial_norm⟩

theorem original_physical_unit_exists :
    ∃ v : FullL2 2, v ∈ pairedGaugeData.physicalSpace ∧ ‖v‖ = 1 :=
  ⟨normalizedFixed52HilbertTrial, normalized_fixed52_physical_unit⟩

#print axioms trial_transport
#print axioms originalGaussianTrial_actualGauge
#print axioms original_fixed52_gauge_equivariant
#print axioms original_fixed52_physical
#print axioms normalized_fixed52_physical
#print axioms normalized_fixed52_physical_unit
#print axioms original_physical_unit_exists

end
end FCP.BFSSFixed52PhysicalMembership
