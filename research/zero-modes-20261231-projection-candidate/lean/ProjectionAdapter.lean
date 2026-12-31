import ProjectionCore
import diagnostics.P3AuxHardyG18HBD68EWeightedRangeEndpointAudit

/-! Uncompiled candidate. Use RD1A's actual weighted pairing and 68E's
actual reducing projection. No new Hardy inequality. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.Fixed52ProjectionAdapter
noncomputable section

open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSCSQF2
open FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift
open FCP.BFSSP3AuxRADC3OriginalPhysicalWeightedChargeGraph
open FCP.BFSSP3AuxCertP0OriginalReciprocalHilbertPairing
open FCP.BFSSRD1A

section Original
variable (M : AlgebraData 2) (G : M.GaugeData)
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian M G
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn M G

theorem original_projection_of_weighted_hardy {ε : ℝ} (hε : 0 < ε)
    (t : (T₀).domain) (ht : ‖(t : G.physicalSpace)‖ = 1)
    (z : PiLp 2 (fun _ : SpinIndex => FullL2 2))
    (hz : ((t : G.physicalSpace), z) ∈
      (originalWeightedPhysicalChargeColumn M G hε).graph)
    (P : G.physicalSpace →L[ℂ] G.physicalSpace)
    (hfix : P (t : G.physicalSpace) = (t : G.physicalSpace))
    (hidem : ∀ x, P (P x) = P x)
    (hsymm : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hcontract : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hreduce : ∀ u : (H₀).domain, ∃ v : (H₀).domain,
      (v : G.physicalSpace) = P (u : G.physicalSpace) ∧ H₀ v = P (H₀ u))
    (K : ℝ) (hK : 0 ≤ K)
    (hHardy : ∀ v : (H₀).domain, P (v : G.physicalSpace) = (v : G.physicalSpace) →
      ‖originalReciprocalHilbertOutputCLM hε
        (T₀ (originalHamiltonianChargeInput M G v))‖ ^ 2 ≤
          16 * K * ‖H₀ v‖ ^ 2) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      (t : G.physicalSpace) - (k : G.physicalSpace) ∈ (H₀).toFun.range.topologicalClosure ∧
      1 - K * (‖z‖ ^ 2 / 16) ≤ ‖(k : G.physicalSpace)‖ ^ 2 := by
  let : CompleteSpace G.physicalSpace := G.physicalSpace_closed.isComplete.completeSpace_coe
  have hc : 0 ≤ K * (‖z‖ ^ 2 / 16) := by positivity
  have hb : ∀ v : (H₀).domain, P (v : G.physicalSpace) = (v : G.physicalSpace) →
      ‖inner ℂ (t : G.physicalSpace) (H₀ v)‖ ^ 2 ≤
        K * (‖z‖ ^ 2 / 16) * ‖H₀ v‖ ^ 2 := by
    intro v hv
    exact original_weighted_range_pairing M G hε t z hz K v (hHardy v hv)
  exact FCP.Fixed52ProjectionCore.projection_of_reduced_range_pairing H₀
    (originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint M G)
    (t : G.physicalSpace) ht P hfix hidem hsymm hcontract hreduce
    (K * (‖z‖ ^ 2 / 16)) hc hb
end Original

open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSRD1A
open FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift
open FCP.BFSSP3AuxRADC3OriginalPhysicalWeightedChargeGraph
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD35

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData
open FCP.BFSSP3AuxHardyG18HBD68E

theorem paired_projection_of_aggregate {ε : ℝ} (hε : 0 < ε)
    (t : (T₀).domain) (ht : ‖(t : P₀)‖ = 1)
    (z : PiLp 2 (fun _ : SpinIndex => FullL2 2))
    (hz : ((t : P₀), z) ∈
      (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph)
    (hfix : pairedRotationHaarProjection ((t : P₀) : FullL2 2) = ((t : P₀) : FullL2 2))
    (K : ℝ) (hK : 0 ≤ K)
    (hHardy : ∀ u : (H₀).domain,
      pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2) →
      ‖originalReciprocalHilbertOutputCLM hε (T₀ (X₀ u))‖ ^ 2 ≤
        16 * K * ‖H₀ u‖ ^ 2) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      (t : P₀) - (k : P₀) ∈ (H₀).toFun.range.topologicalClosure ∧
      1 - K * (‖z‖ ^ 2 / 16) ≤ ‖(k : P₀)‖ ^ 2 := by
  obtain ⟨hidem, hsymm, hcontract⟩ := pairedPhysicalHaarProjection_properties
  have htfix : pairedPhysicalHaarProjection (t : P₀) = (t : P₀) :=
    Subtype.ext ((pairedPhysicalHaarProjection_coe (t : P₀)).trans hfix)
  refine original_projection_of_weighted_hardy pairedAlgebraData pairedGaugeData hε t ht z hz
    pairedPhysicalHaarProjection htfix hidem hsymm hcontract
    pairedPhysicalHaarProjection_reducesHamiltonian K
    hK ?_
  intro u hu
  exact hHardy u ((pairedPhysicalHaarProjection_coe (u : P₀)).symm.trans
    (congrArg (fun x : P₀ => (x : FullL2 2)) hu))

#print axioms original_projection_of_weighted_hardy
#print axioms paired_projection_of_aggregate

end
end FCP.Fixed52ProjectionAdapter
