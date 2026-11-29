import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSRD1BOriginalIndividualHardy

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSRD1BIndependent
noncomputable section
open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSNAG0
open FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSCSQF1 FCP.BFSSRD1A FCP.BFSSRD1B
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift
open FCP.BFSSP3AuxRADC3OriginalPhysicalWeightedChargeGraph

local notation "E₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

/-- Actual paired kernel consumer with only per-charge Hardy hypotheses
on second-charge domain inputs from the fixed subspace. -/
theorem pairedNonzeroKernelFromIndividualHardy {ε : ℝ} (hε : 0 < ε)
    (t : (T₀).domain) (ht : ‖(t : E₀)‖ = 1)
    (z : PiLp 2 (fun _ : SpinIndex => FullL2 2))
    (hz : ((t : E₀), z) ∈
      (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph)
    (P : E₀ →L[ℂ] E₀)
    (hfix : P (t : E₀) = (t : E₀))
    (hidem : ∀ x, P (P x) = P x)
    (hsymm : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hcontract : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hreduce : ∀ u : (H₀).domain, ∃ v : (H₀).domain,
      (v : E₀) = P (u : E₀) ∧ H₀ v = P (H₀ u))
    (K : ℝ) (hK : 0 ≤ K)
    (hHardy : ∀ u : (H₀).domain, P (u : E₀) = (u : E₀) →
      ∀ (a : SpinIndex) (w : (Q₀ a).domain),
        (w : E₀) = Q₀ a (pairedIndividualInput a (X₀ u)) →
        ‖originalReciprocalFullL2CLM hε ((w : E₀) : FullL2 2)‖ ^ 2 ≤
          K * ‖Q₀ a w‖ ^ 2)
    (hsmall : K * (‖z‖ ^ 2 / 16) < 1) :
    ∃ k : (H₀).domain, (k : E₀) ≠ 0 ∧ H₀ k = 0 := by
  have hagg : ∀ v : (H₀).domain, P (v : E₀) = (v : E₀) →
      ‖originalReciprocalHilbertOutputCLM hε (T₀ (X₀ v))‖ ^ 2 ≤
        16 * K * ‖H₀ v‖ ^ 2 := by
    intro v hv
    exact paired_aggregate_hardy hε K v (hHardy v hv)
  obtain ⟨k, hk, hnorm⟩ :=
    original_kernel_of_weighted_hardy pairedAlgebraData pairedGaugeData
      hε t ht z hz P hfix hidem hsymm hcontract hreduce K hK hagg
  refine ⟨k, ?_, hk⟩
  intro hzero
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm
  linarith

#print axioms pairedNonzeroKernelFromIndividualHardy
end
end FCP.BFSSRD1BIndependent
