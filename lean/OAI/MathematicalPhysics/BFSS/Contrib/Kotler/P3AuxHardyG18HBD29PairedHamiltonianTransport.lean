import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD28PairedNativeChargeColumnTransport
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6H5E8BEOriginalNormalizedPhysicalHamiltonianProbe

/-! Paired plane covariance of the original physical Hamiltonian. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD29
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BA
open FCP.BFSSSU2PhysicalDomainL6H5E8BC FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD28
open scoped BigOperators

section Abstract

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

private theorem inner_apply_symm (U : E ≃ₗᵢ[ℂ] E) (x y : E) :
    inner ℂ (U x) y = inner ℂ x (U.symm y) := by
  calc
    _ = inner ℂ (U x) (U (U.symm y)) :=
      congrArg (fun z => inner ℂ (U x) z) (U.apply_symm_apply y).symm
    _ = _ := U.inner_map_map x (U.symm y)

private theorem mix_inner_adjoint (U : E ≃ₗᵢ[ℂ] E) (S : ι → ι → ℝ) (x y : ι → E) :
    (∑ b, inner ℂ (∑ a, (↑(S b a) : ℂ) • U (x a)) (y b)) =
      ∑ a, inner ℂ (x a) (∑ b, (↑(S b a) : ℂ) • U.symm (y b)) := by
  calc
    _ = ∑ b, ∑ a, (↑(S b a) : ℂ) * inner ℂ (x a) (U.symm (y b)) := by
      simp only [sum_inner, inner_smul_left, Complex.conj_ofReal, inner_apply_symm U]
    _ = ∑ a, ∑ b, (↑(S b a) : ℂ) * inner ℂ (x a) (U.symm (y b)) :=
      Finset.sum_comm
    _ = _ := by simp only [inner_sum, inner_smul_right]

/-- Transport a weak representative using the forward and inverse charge formulas. -/
private theorem transport_hamiltonian (P : Submodule ℂ E)
    (T : P →ₗ.[ℂ] PiLp 2 (fun _ : ι => E)) (H : P →ₗ.[ℂ] P)
    (U : E ≃ₗᵢ[ℂ] E) (S : ι → ι → ℝ)
    (hP : IsClosed (P : Set E)) (hd : Dense (T.domain : Set P))
    (hdom : H.domain ≤ T.domain)
    (hweak : ∀ (u : T.domain) (w : P),
      (∀ v : T.domain, inner ℂ w (v : P) = (1 / 16 : ℂ) * inner ℂ (T u) (T v)) ↔
      ∃ h : (u : P) ∈ H.domain, w = H ⟨u, h⟩)
    (forward : ∀ u : T.domain, ∃ v : T.domain,
      (((v : P) : E), fun b : ι => T v b) =
        (U ((u : P) : E), fun b : ι => ∑ a, (↑(S b a) : ℂ) • U (T u a)))
    (inverse : ∀ u : T.domain, ∃ v : T.domain,
      (((v : P) : E), fun a : ι => T v a) =
        (U.symm ((u : P) : E), fun a : ι => ∑ b, (↑(S b a) : ℂ) • U.symm (T u b)))
    (u : H.domain) :
    ∃ v : H.domain, (((v : P) : E), ((H v : P) : E)) =
      (U ((u : P) : E), U ((H u : P) : E)) := by
  let uT : T.domain := ⟨(u : P), hdom u.property⟩
  obtain ⟨u', hu'⟩ := forward uT
  let A : Set P := {x | U (x : E) ∈ P}
  have hA : IsClosed A := hP.preimage (U.continuous.comp continuous_subtype_val)
  have hsub : (T.domain : Set P) ⊆ A := by
    intro x hx
    obtain ⟨v, hv⟩ := forward ⟨x, hx⟩
    have he : ((v : P) : E) = U (x : E) := congrArg Prod.fst hv
    change U (x : E) ∈ P
    rw [← he]
    exact (v : P).property
  let w : P := ⟨U ((H u : P) : E), (closure_minimal hsub hA) (hd (H u))⟩
  have hstart := (hweak uT (H u)).mpr ⟨u.property, rfl⟩
  have htest (v' : T.domain) :
      inner ℂ w (v' : P) = (1 / 16 : ℂ) * inner ℂ (T u') (T v') := by
    obtain ⟨v, hv⟩ := inverse v'
    have hvstate : ((v : P) : E) = U.symm ((v' : P) : E) := congrArg Prod.fst hv
    have huout (b : ι) : T u' b = ∑ a, (↑(S b a) : ℂ) • U (T uT a) :=
      congrFun (congrArg Prod.snd hu') b
    have hvout (a : ι) : T v a = ∑ b, (↑(S b a) : ℂ) • U.symm (T v' b) :=
      congrFun (congrArg Prod.snd hv) a
    have hcol : inner ℂ (T u') (T v') = inner ℂ (T uT) (T v) := by
      simpa only [PiLp.inner_apply, huout, hvout] using
        mix_inner_adjoint U S (fun a => T uT a) (fun b => T v' b)
    calc
      inner ℂ w (v' : P) = inner ℂ (H u) (v : P) := by
        change inner ℂ (U ((H u : P) : E)) ((v' : P) : E) =
          inner ℂ ((H u : P) : E) ((v : P) : E)
        rw [hvstate]
        exact inner_apply_symm U _ _
      _ = (1 / 16 : ℂ) * inner ℂ (T uT) (T v) := hstart v
      _ = _ := congrArg (fun z : ℂ => (1 / 16 : ℂ) * z) hcol.symm
  obtain ⟨huH, hw⟩ := (hweak u' w).mp htest
  have hstate : ((u' : P) : E) = U ((u : P) : E) :=
    congrArg (fun q : E × (ι → E) => q.1) hu'
  exact ⟨⟨(u' : P), huH⟩, Prod.ext hstate
    (congrArg (fun y : P => (y : E)) hw.symm)⟩

end Abstract

private theorem nativeHamiltonian_domain_le (M : AlgebraData 2) (G : M.GaugeData) :
    (originalMinimalPhysicalNormalizedHamiltonian M G).domain ≤
      (originalMinimalPhysicalHilbertChargeColumn M G).domain := by
  rw [originalMinimalPhysicalNormalizedHamiltonian_domain]
  exact naturalComp_domain_le

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

set_option maxRecDepth 4096 in
theorem pairedPlanePushforward_nativeHamiltonian (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (u : (H₀).domain) :
    ∃ v : (H₀).domain, (((v : P₀) : FullL2 2), ((H₀ v : P₀) : FullL2 2)) =
      (pairedPlaneL2Action i t ((u : P₀) : FullL2 2),
        pairedPlaneL2Action i t ((H₀ u : P₀) : FullL2 2)) :=
  transport_hamiltonian P₀ T₀ H₀ (pairedPlaneL2Action i t)
    (fun b a => realSpinPlaneRotation pairedAlgebraData i t b a)
    pairedGaugeData.physicalSpace_closed
    (originalMinimalPhysicalHilbertChargeColumn_domain_dense_unconditional pairedAlgebraData pairedGaugeData)
    (nativeHamiltonian_domain_le pairedAlgebraData pairedGaugeData)
    (originalMinimalPhysicalNormalizedHamiltonian_weakForm_iff pairedAlgebraData pairedGaugeData)
    (pairedPlanePushforward_nativeChargeColumn i hi t)
    (pairedPlanePullback_nativeChargeColumn i hi t) u

set_option maxRecDepth 4096 in
theorem pairedPlanePullback_nativeHamiltonian (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (u : (H₀).domain) :
    ∃ v : (H₀).domain, (((v : P₀) : FullL2 2), ((H₀ v : P₀) : FullL2 2)) =
      ((pairedPlaneL2Action i t).symm ((u : P₀) : FullL2 2),
        (pairedPlaneL2Action i t).symm ((H₀ u : P₀) : FullL2 2)) :=
  transport_hamiltonian P₀ T₀ H₀ (pairedPlaneL2Action i t).symm
    (fun a b => realSpinPlaneRotation pairedAlgebraData i t b a)
    pairedGaugeData.physicalSpace_closed
    (originalMinimalPhysicalHilbertChargeColumn_domain_dense_unconditional pairedAlgebraData pairedGaugeData)
    (nativeHamiltonian_domain_le pairedAlgebraData pairedGaugeData)
    (originalMinimalPhysicalNormalizedHamiltonian_weakForm_iff pairedAlgebraData pairedGaugeData)
    (pairedPlanePullback_nativeChargeColumn i hi t)
    (pairedPlanePushforward_nativeChargeColumn i hi t) u

#print axioms pairedPlanePushforward_nativeHamiltonian
#print axioms pairedPlanePullback_nativeHamiltonian
end
end FCP.BFSSP3AuxHardyG18HBD29
