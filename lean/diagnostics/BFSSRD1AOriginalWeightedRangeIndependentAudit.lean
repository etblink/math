import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSRD1AOriginalWeightedRange

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSRD1AIndependent
noncomputable section
open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift
open FCP.BFSSP3AuxRADC3OriginalPhysicalWeightedChargeGraph
open FCP.BFSSRD1A

local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "E₀" => pairedGaugeData.physicalSpace

/-- Strict certificate consumer for the literal original paired physical H.
All remaining physical premises are visible; no abstract proxy H. -/
theorem pairedNonzeroKernelFromWeightedHardy {ε : ℝ} (hε : 0 < ε)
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
    (hHardy : ∀ v : (H₀).domain, P (v : E₀) = (v : E₀) →
      ‖originalReciprocalHilbertOutputCLM hε
        (T₀ (originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData v))‖ ^ 2 ≤
          16 * K * ‖H₀ v‖ ^ 2)
    (hsmall : K * (‖z‖ ^ 2 / 16) < 1) :
    ∃ k : (H₀).domain, (k : E₀) ≠ 0 ∧ H₀ k = 0 := by
  obtain ⟨k, hk, hnorm⟩ :=
    original_kernel_of_weighted_hardy pairedAlgebraData pairedGaugeData
      hε t ht z hz P hfix hidem hsymm hcontract hreduce K hK hHardy
  refine ⟨k, ?_, hk⟩
  intro hzero
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm
  linarith

#print axioms pairedNonzeroKernelFromWeightedHardy
end
end FCP.BFSSRD1AIndependent
