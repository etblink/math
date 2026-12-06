import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSRD1AOriginalWeightedRange
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD33PairedRotationHaarProjection
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD35RegulatedGraphLimit

/-! Restrict the original rotation projection to the physical space and bind the weighted range theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD68E
noncomputable section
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

private theorem inner_comm_of_residual_orthogonal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E → E) (h : ∀ x y, inner ℂ (x - A x) (A y) = 0) (x y : E) :
    inner ℂ (A x) y = inner ℂ x (A y) := by
  have hx := h x y
  have hy := h y x
  rw [inner_sub_left, sub_eq_zero] at hx
  rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero] at hy
  exact hy.trans hx.symm

attribute [local irreducible] pairedAlgebraData pairedGaugeData pairedRotationHaarProjection

/-- The original ambient Haar projection restricted to the physical Hilbert space. -/
def pairedPhysicalHaarProjection : P₀ →L[ℂ] P₀ :=
  pairedRotationHaarProjection.restrict (p := P₀) (q := P₀)
    (fun x hx => pairedRotationHaarProjection_mem_physical ⟨x, hx⟩)

theorem pairedPhysicalHaarProjection_coe (x : P₀) :
    (pairedPhysicalHaarProjection x : FullL2 2) = pairedRotationHaarProjection (x : FullL2 2) :=
  rfl

private theorem pairedHaar_inner_comm (x y : FullL2 2) :
    inner ℂ (pairedRotationHaarProjection x) y = inner ℂ x (pairedRotationHaarProjection y) :=
  inner_comm_of_residual_orthogonal pairedRotationHaarProjection
    (fun v w => pairedRotationHaarProjection_residual_orthogonal v _
      (pairedRotationHaarProjection_mem_fixed w)) x y

/-- Restriction preserves idempotence, symmetry and contractivity. -/
theorem pairedPhysicalHaarProjection_properties :
    (∀ x, pairedPhysicalHaarProjection (pairedPhysicalHaarProjection x) =
      pairedPhysicalHaarProjection x) ∧
    (∀ x y, inner ℂ (pairedPhysicalHaarProjection x) y =
      inner ℂ x (pairedPhysicalHaarProjection y)) ∧
    (∀ x, ‖pairedPhysicalHaarProjection x‖ ≤ ‖x‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    simpa only [pairedPhysicalHaarProjection_coe] using
      pairedRotationHaarProjection_idempotent (x : FullL2 2)
  · intro x y
    change inner ℂ (pairedPhysicalHaarProjection x : FullL2 2) (y : FullL2 2) =
      inner ℂ (x : FullL2 2) (pairedPhysicalHaarProjection y : FullL2 2)
    simpa only [pairedPhysicalHaarProjection_coe] using
      pairedHaar_inner_comm (x : FullL2 2) (y : FullL2 2)
  · intro x
    change ‖(pairedPhysicalHaarProjection x : FullL2 2)‖ ≤ ‖(x : FullL2 2)‖
    rw [pairedPhysicalHaarProjection_coe]
    exact (pairedRotationHaarProjection.le_opNorm (x : FullL2 2)).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right pairedRotationHaarProjection_norm_le_one (norm_nonneg (x : FullL2 2)))

#print axioms pairedPhysicalHaarProjection_properties

/-- The restricted projection reduces the original physical Hamiltonian on its native domain. -/
theorem pairedPhysicalHaarProjection_reducesHamiltonian (u : (H₀).domain) :
    ∃ v : (H₀).domain, (v : P₀) = pairedPhysicalHaarProjection (u : P₀) ∧
      H₀ v = pairedPhysicalHaarProjection (H₀ u) := by
  obtain ⟨v, hv⟩ := pairedRotationHaarProjection_physicalHamiltonian u
  refine ⟨v, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact (congrArg Prod.fst hv).trans (pairedPhysicalHaarProjection_coe (u : P₀)).symm
  · exact (congrArg Prod.snd hv).trans (pairedPhysicalHaarProjection_coe (H₀ u)).symm

#print axioms pairedPhysicalHaarProjection_reducesHamiltonian

/-- Supply the original physical reducing projection and the qualified regulated constant to RD1A. -/
theorem pairedKernel_of_fixed_weighted_trial_of_aggregate {ε : ℝ} (hε : 0 < ε)
    (t : (T₀).domain) (ht : ‖(t : P₀)‖ = 1)
    (z : PiLp 2 (fun _ : SpinIndex => FullL2 2))
    (hz : ((t : P₀), z) ∈
      (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph)
    (hfix : pairedRotationHaarProjection ((t : P₀) : FullL2 2) = ((t : P₀) : FullL2 2))
    (hHardy : ∀ u : (H₀).domain,
      pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2) →
      ‖originalReciprocalHilbertOutputCLM hε (T₀ (X₀ u))‖ ^ 2 ≤
        16 * regulatedHardyConstant * ‖H₀ u‖ ^ 2) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      1 - regulatedHardyConstant * (‖z‖ ^ 2 / 16) ≤ ‖(k : P₀)‖ ^ 2 := by
  obtain ⟨hidem, hsymm, hcontract⟩ := pairedPhysicalHaarProjection_properties
  have htfix : pairedPhysicalHaarProjection (t : P₀) = (t : P₀) :=
    Subtype.ext ((pairedPhysicalHaarProjection_coe (t : P₀)).trans hfix)
  refine original_kernel_of_weighted_hardy pairedAlgebraData pairedGaugeData hε t ht z hz
    pairedPhysicalHaarProjection htfix hidem hsymm hcontract
    pairedPhysicalHaarProjection_reducesHamiltonian regulatedHardyConstant
    regulatedHardyConstant_nonneg ?_
  intro u hu
  exact hHardy u ((pairedPhysicalHaarProjection_coe (u : P₀)).symm.trans
    (congrArg (fun x : P₀ => (x : FullL2 2)) hu))

#print axioms pairedKernel_of_fixed_weighted_trial_of_aggregate
end
end FCP.BFSSP3AuxHardyG18HBD68E
