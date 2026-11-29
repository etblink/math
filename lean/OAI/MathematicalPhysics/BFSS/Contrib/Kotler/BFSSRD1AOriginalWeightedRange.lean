import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSRD0RangeDuality
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQF2OriginalCommonSquare
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxCertP0OriginalReciprocalHilbertPairing

/-! RD1A: actual weighted graph and normalized Hamiltonian range adapter.
Prospective until strict source and independent paired consumer acceptance.
The aggregate Hardy estimate and reducing projection remain explicit premises. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSRD1A
noncomputable section

open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSCSQF2
open FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift
open FCP.BFSSP3AuxRADC3OriginalPhysicalWeightedChargeGraph
open FCP.BFSSP3AuxCertP0OriginalReciprocalHilbertPairing

section AbstractReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A contractive symmetric reducing projection extends a fixed-input
range estimate to the full natural domain, without unfolding any physical
operator. This is the projection adapter for the qualified RD0 theorem. -/
theorem kernel_of_reduced_range_pairing (H : E →ₗ.[ℂ] E)
    (hH : IsSelfAdjoint H) (psi : E) (hpsi : ‖psi‖ = 1)
    (P : E →L[ℂ] E) (hfix : P psi = psi)
    (hidem : ∀ x, P (P x) = P x)
    (hsymm : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hcontract : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hreduce : ∀ u : H.domain, ∃ v : H.domain,
      (v : E) = P (u : E) ∧ H v = P (H u))
    (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ v : H.domain, P (v : E) = (v : E) →
      ‖inner ℂ psi (H v)‖ ^ 2 ≤ c * ‖H v‖ ^ 2) :
    ∃ k : H.domain, H k = 0 ∧ 1 - c ≤ ‖(k : E)‖ ^ 2 := by
  apply FCP.BFSSRD0.kernel_member_of_range_pairing H hH psi hpsi c hc
  intro u
  obtain ⟨v, hv, hvH⟩ := hreduce u
  have hvfix : P (v : E) = (v : E) := by
    rw [hv, hidem]
  have hp : inner ℂ psi (H u) = inner ℂ psi (H v) :=
    (congrArg (fun x : E => inner ℂ x (H u)) hfix.symm).trans
      ((hsymm psi (H u)).trans
        (congrArg (fun x : E => inner ℂ psi x) hvH.symm))
  have hn : ‖H v‖ ≤ ‖H u‖ :=
    (congrArg (fun x : E => ‖x‖) hvH).trans_le (hcontract (H u))
  have hn2 : ‖H v‖ ^ 2 ≤ ‖H u‖ ^ 2 := by
    gcongr
  calc
    ‖inner ℂ psi (H u)‖ ^ 2 = ‖inner ℂ psi (H v)‖ ^ 2 :=
      congrArg (fun x : ℂ => ‖x‖ ^ 2) hp
    _ ≤ c * ‖H v‖ ^ 2 := hb v hvfix
    _ ≤ c * ‖H u‖ ^ 2 := mul_le_mul_of_nonneg_left hn2 hc

end AbstractReduction

variable (M : AlgebraData 2) (G : M.GaugeData)
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian M G
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn M G

/-- Reuse the native inclusion of the natural Hamiltonian domain. -/
def originalHamiltonianChargeInput (u : (H₀).domain) : (T₀).domain :=
  ⟨(u : G.physicalSpace), source_hamiltonian_domain_le M G u.property⟩

/-- The actual weighted graph and normalized weak form give the exact
range pairing bound at any input satisfying the aggregate Hardy bound. -/
theorem original_weighted_range_pairing {ε : ℝ} (hε : 0 < ε)
    (t : (T₀).domain) (z : PiLp 2 (fun _ : SpinIndex => FullL2 2))
    (hz : ((t : G.physicalSpace), z) ∈
      (originalWeightedPhysicalChargeColumn M G hε).graph)
    (K : ℝ) (u : (H₀).domain)
    (hb : ‖originalReciprocalHilbertOutputCLM hε
      (T₀ (originalHamiltonianChargeInput M G u))‖ ^ 2 ≤
        16 * K * ‖H₀ u‖ ^ 2) :
    ‖inner ℂ (t : G.physicalSpace) (H₀ u)‖ ^ 2 ≤
      K * (‖z‖ ^ 2 / 16) * ‖H₀ u‖ ^ 2 := by
  let v := originalHamiltonianChargeInput M G u
  let y := originalReciprocalHilbertOutputCLM hε (T₀ v)
  have hweak : inner ℂ (H₀ u) (t : G.physicalSpace) =
      (1 / 16 : ℂ) * inner ℂ (T₀ v) (T₀ t) :=
    ((originalMinimalPhysicalNormalizedHamiltonian_weakForm_iff M G v (H₀ u)).mpr
      ⟨u.property, rfl⟩) t
  have hpair : inner ℂ (T₀ t) (T₀ v) = inner ℂ z y :=
    originalWeightedChargeGraph_pairing M G hε t z (T₀ v) hz
  have hn : ‖inner ℂ (t : G.physicalSpace) (H₀ u)‖ =
      (1 / 16 : ℝ) * ‖inner ℂ z y‖ := by
    rw [norm_inner_symm (𝕜 := ℂ) (t : G.physicalSpace) (H₀ u), hweak,
      norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat,
      norm_inner_symm (𝕜 := ℂ) (T₀ v) (T₀ t), hpair]
  have hc := norm_inner_le_norm (𝕜 := ℂ) z y
  have hc2 : ‖inner ℂ z y‖ ^ 2 ≤ (‖z‖ * ‖y‖) ^ 2 := by
    gcongr
  have hy : ‖y‖ ^ 2 ≤ 16 * K * ‖H₀ u‖ ^ 2 := hb
  calc
    ‖inner ℂ (t : G.physicalSpace) (H₀ u)‖ ^ 2 =
        ‖inner ℂ z y‖ ^ 2 / 256 := by rw [hn]; ring
    _ ≤ (‖z‖ * ‖y‖) ^ 2 / 256 := by linarith only [hc2]
    _ = ‖z‖ ^ 2 * ‖y‖ ^ 2 / 256 := by ring
    _ ≤ ‖z‖ ^ 2 * (16 * K * ‖H₀ u‖ ^ 2) / 256 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hy (sq_nonneg ‖z‖)) (by norm_num)
    _ = K * (‖z‖ ^ 2 / 16) * ‖H₀ u‖ ^ 2 := by ring

/-- Original physical kernel-member conclusion, conditional on the
actual reducing map, fixed normalized trial and aggregate Hardy bound.
No spectral calculus or assumed normalized pairing. -/
theorem original_kernel_of_weighted_hardy {ε : ℝ} (hε : 0 < ε)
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
      1 - K * (‖z‖ ^ 2 / 16) ≤ ‖(k : G.physicalSpace)‖ ^ 2 := by
  let : CompleteSpace G.physicalSpace := G.physicalSpace_closed.isComplete.completeSpace_coe
  have hc : 0 ≤ K * (‖z‖ ^ 2 / 16) := by positivity
  have hb : ∀ v : (H₀).domain, P (v : G.physicalSpace) = (v : G.physicalSpace) →
      ‖inner ℂ (t : G.physicalSpace) (H₀ v)‖ ^ 2 ≤
        K * (‖z‖ ^ 2 / 16) * ‖H₀ v‖ ^ 2 := by
    intro v hv
    exact original_weighted_range_pairing M G hε t z hz K v (hHardy v hv)
  exact kernel_of_reduced_range_pairing H₀
    (originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint M G)
    (t : G.physicalSpace) ht P hfix hidem hsymm hcontract hreduce
    (K * (‖z‖ ^ 2 / 16)) hc hb

#print axioms kernel_of_reduced_range_pairing
#print axioms originalHamiltonianChargeInput
#print axioms original_weighted_range_pairing
#print axioms original_kernel_of_weighted_hardy

end
end FCP.BFSSRD1A
