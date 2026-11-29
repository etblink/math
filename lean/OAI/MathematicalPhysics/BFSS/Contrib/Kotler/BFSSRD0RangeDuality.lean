import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic

/-! RD0: range-duality fidelity on the actual natural domain.
Prospective until strict source and independent consumer qualification. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSRD0
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The orthogonal component of the closed range is in the actual domain
and is annihilated by a self-adjoint partial operator. -/
theorem kernel_member_of_range_pairing (H : E →ₗ.[ℂ] E)
    (hH : IsSelfAdjoint H) (psi : E) (hpsi : ‖psi‖ = 1)
    (c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ u : H.domain, ‖inner ℂ psi (H u)‖ ^ 2 ≤ c * ‖H u‖ ^ 2) :
    ∃ k : H.domain, H k = 0 ∧ 1 - c ≤ ‖(k : E)‖ ^ 2 := by
  let L : Submodule ℂ E := H.toFun.range.topologicalClosure
  let : CompleteSpace L := by
    dsimp [L]
    infer_instance
  have hleft : Continuous (fun x : E => ‖inner ℂ psi x‖ ^ 2) := by
    fun_prop
  have hright : Continuous (fun x : E => c * ‖x‖ ^ 2) := by
    fun_prop
  have hclosed : IsClosed {x : E | ‖inner ℂ psi x‖ ^ 2 ≤ c * ‖x‖ ^ 2} :=
    isClosed_le hleft hright
  have hsub : (H.toFun.range : Set E) ⊆
      {x : E | ‖inner ℂ psi x‖ ^ 2 ≤ c * ‖x‖ ^ 2} := by
    intro x hx
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hx
    exact hb u
  obtain ⟨r, hr, k, hk, hdecomp⟩ := L.exists_add_mem_mem_orthogonal psi
  have hrbound : ‖inner ℂ psi r‖ ^ 2 ≤ c * ‖r‖ ^ 2 :=
    closure_minimal hsub hclosed hr
  have hkr : inner ℂ k r = 0 := (L.mem_orthogonal' k).mp hk r hr
  have hrk : inner ℂ r k = 0 := (L.mem_orthogonal k).mp hk r hr
  have hpair : inner ℂ psi r = inner ℂ r r := by
    rw [hdecomp, inner_add_left, hkr, add_zero]
  have hn : ‖inner ℂ r r‖ = ‖r‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow]
    simp
  rw [hpair, hn] at hrbound
  have hrle : ‖r‖ ^ 2 ≤ c := by
    by_cases hz : ‖r‖ = 0
    · simpa [hz] using hc
    · have hp : 0 < ‖r‖ ^ 2 := sq_pos_of_ne_zero hz
      have hh : (‖r‖ ^ 2) * (‖r‖ ^ 2) ≤ c * (‖r‖ ^ 2) := by
        simpa only [pow_two] using hrbound
      by_contra! hgt
      have hp' : 0 < (‖r‖ ^ 2 - c) * ‖r‖ ^ 2 := mul_pos (sub_pos.mpr hgt) hp
      nlinarith only [hh, hp']
  have hpyth : (1 : ℝ) = ‖r‖ ^ 2 + ‖k‖ ^ 2 := by
    have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) r k hrk
    rw [← hdecomp, hpsi] at he
    simpa only [pow_two, one_mul] using he
  have hweak : ∀ u : H.domain, inner ℂ (0 : E) (u : E) = inner ℂ k (H u) := by
    intro u
    have hu : H u ∈ L := H.toFun.range.le_topologicalClosure (LinearMap.mem_range.mpr ⟨u, rfl⟩)
    rw [(L.mem_orthogonal' k).mp hk (H u) hu, inner_zero_left]
  have hkA : k ∈ H.adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists k ⟨0, hweak⟩
  have hAout : H.adjoint ⟨k, hkA⟩ = 0 :=
    LinearPMap.adjoint_apply_eq hH.dense_domain ⟨k, hkA⟩ hweak
  have hg : (k, (0 : E)) ∈ H.adjoint.graph :=
    (LinearPMap.mem_graph_iff H.adjoint).mpr ⟨⟨k, hkA⟩, rfl, hAout⟩
  rw [LinearPMap.isSelfAdjoint_def.mp hH] at hg
  obtain ⟨v, hv, hv0⟩ := (LinearPMap.mem_graph_iff H).mp hg
  refine ⟨v, hv0, ?_⟩
  change 1 - c ≤ ‖(v : E)‖ ^ 2
  change (v : E) = k at hv
  rw [hv]
  linarith

#print axioms kernel_member_of_range_pairing

end
end FCP.BFSSRD0
