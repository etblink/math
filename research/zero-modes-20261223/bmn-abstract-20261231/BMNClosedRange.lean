import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Tactic.Linarith

/-! Abstract lower bound for the adjoint of a closed densely defined,
bounded-below operator. No compactness or boundedness of the charge is assumed.
The BFSS parity-block identification is a separate obligation. -/

set_option autoImplicit false
namespace FCP.BMNClosedRange
noncomputable section
open Filter Topology

variable {O E : Type*} [NormedAddCommGroup O] [InnerProductSpace ℂ O]
  [CompleteSpace O] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A closed operator bounded below has closed range. -/
theorem range_closed (B : O →ₗ.[ℂ] E) (hclosed : B.IsClosed)
    (g : ℝ) (hg : 0 < g) (hB : ∀ x : B.domain, g * ‖(x : O)‖ ≤ ‖B x‖) :
    IsClosed (LinearMap.range B.toFun : Set E) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  obtain ⟨f, hf, hfy⟩ := mem_closure_iff_seq_limit.mp hy
  choose v hv using hf
  have hv' : ∀ n, B (v n) = f n := hv
  have hc : CauchySeq (fun n : ℕ => (v n : O)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hfy.cauchySeq (g * ε) (mul_pos hg hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hB (v m - v n)
    change g * ‖(v m : O) - (v n : O)‖ ≤ ‖B (v m - v n)‖ at h
    rw [B.map_sub, hv' m, hv' n] at h
    have hb := hN m hm n hn
    rw [dist_eq_norm] at hb ⊢
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h hb) (le_of_lt hg)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hm : (x,y) ∈ B.graph := hclosed.mem_of_tendsto
    (hx.prodMk_nhds hfy) (Filter.Eventually.of_forall fun n =>
      (B.mem_graph_iff).mpr ⟨v n, rfl, hv n⟩)
  obtain ⟨z, _, hz⟩ := B.mem_graph_iff.mp hm
  exact ⟨z, hz⟩

/-- The orthogonal complement of the range is the adjoint kernel.
In particular its elements do belong to the adjoint domain. -/
theorem range_orthogonal_eq_ker (B : O →ₗ.[ℂ] E) (hd : Dense (B.domain : Set O)) :
    (LinearMap.range B.toFun)ᗮ = B.adjoint.ker := by
  ext x
  constructor
  · intro hx
    have hz : ∀ y : B.domain, inner ℂ x (B y) = 0 := by
      intro y
      have h := (Submodule.mem_orthogonal _ _).mp hx (B y) ⟨y,rfl⟩
      rw [← inner_conj_symm, h]
      simp
    have hm : x ∈ B.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists x
      ⟨0, fun y => by simp [hz y]⟩
    have hzero : B.adjoint ⟨x,hm⟩ = 0 := LinearPMap.adjoint_apply_eq hd _ (fun y => by simp [hz y])
    exact B.adjoint.mem_ker_iff.mpr ⟨⟨x,hm⟩,rfl,hzero⟩
  · intro hx
    obtain ⟨z,rfl,hzero⟩ := B.adjoint.mem_ker_iff.mp hx
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y,rfl⟩
    have h := LinearPMap.adjoint_isFormalAdjoint (T := B) hd z y
    rw [hzero, inner_zero_left] at h
    change 0 = inner ℂ (z : E) (B.toFun y) at h
    rw [← inner_conj_symm, ← h]
    simp

/-- A bound on the odd-to-even block implies a gap on the even-to-odd
adjoint block off its kernel. The range projection is supplied explicitly;
closedness of the range follows from range_closed. -/
theorem adjoint_projection_gap (B : O →ₗ.[ℂ] E) (hd : Dense (B.domain : Set O))
    [(LinearMap.range B.toFun).HasOrthogonalProjection]
    (g : ℝ) (hg : 0 < g) (hB : ∀ y : B.domain, g * ‖(y : O)‖ ≤ ‖B y‖)
    (x : B.adjoint.domain) :
    g * ‖(LinearMap.range B.toFun).starProjection (x : E)‖ ≤ ‖B.adjoint x‖ := by
  let R := LinearMap.range B.toFun
  let p := R.starProjection (x : E)
  have hp : p ∈ R := Submodule.starProjection_apply_mem R _
  obtain ⟨y, hy⟩ := hp
  have hinner : inner ℂ p p = inner ℂ (B.adjoint x) (y : O) := by
    have h := LinearPMap.adjoint_isFormalAdjoint (T := B) hd x y
    change inner ℂ (B.adjoint x) (y : O) = inner ℂ (x : E) (B y) at h
    change B y = p at hy
    rw [hy] at h
    rw [h]
    have hh : R.starProjection p = p := Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem R _)
    calc
      inner ℂ p p = inner ℂ (x : E) (R.starProjection p) :=
        Submodule.inner_starProjection_left_eq_right R _ _
      _ = _ := by rw [hh]
  have hn : ‖p‖ ^ 2 ≤ ‖B.adjoint x‖ * ‖(y : O)‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_re_eq_norm, hinner]
    exact norm_inner_le_norm _ _
  have hl := hB y
  change B y = p at hy
  rw [hy] at hl
  change g * ‖p‖ ≤ ‖B.adjoint x‖
  by_cases hp0 : ‖p‖ = 0
  · simp [hp0, norm_nonneg]
  have hpos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
  have hh1 := mul_le_mul_of_nonneg_left hn (le_of_lt hg)
  have hh2 := mul_le_mul_of_nonneg_left hl (norm_nonneg (B.adjoint x))
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [hh1,hh2]

end
end FCP.BMNClosedRange

#print axioms FCP.BMNClosedRange.range_closed
#print axioms FCP.BMNClosedRange.range_orthogonal_eq_ker
#print axioms FCP.BMNClosedRange.adjoint_projection_gap
