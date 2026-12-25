import ClosedMultiplet

/-! LOCAL CANDIDATE, not qualified. From approximate eigenvectors of one charge to approximate eigenvectors of the Hamiltonian.

`A` is self-adjoint and `H = A²` with exact domains. If `‖A ψ − k ψ‖ ≤ δ ‖ψ‖` has nonzero solutions for every `δ > 0`, then `‖H u − k² u‖ < ε ‖u‖` has nonzero solutions for every
`ε > 0`. The `ψ` only need to be in the domain of `A`. No second derivatives of trial functions are needed later. -/
set_option autoImplicit false

namespace FCP.ApproxSpectrum
noncomputable section
open Filter Topology
open FCP.BFSSSU2PhysicalDomainL6H5E8BC

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A self-adjoint operator bounded below away from `c` maps onto the whole space after subtracting `c`. -/
theorem surjective_of_bounded_below [CompleteSpace E] {H : E →ₗ.[ℂ] E} (hH : IsSelfAdjoint H) {c ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : H.domain, ε * ‖(x : E)‖ ≤ ‖H x - (c : ℂ) • (x : E)‖) (y : E) : ∃ x : H.domain, H x - (c : ℂ) • (x : E) = y := by
  let T : H.domain →ₗ[ℂ] E := H.toFun - (c : ℂ) • H.domain.subtype
  have hT : ∀ x, T x = H x - (c : ℂ) • (x : E) := fun _ => rfl
  have hs : ∀ x z : H.domain, inner ℂ (H x) (z : E) = inner ℂ (x : E) (H z) := fun x z => by
    have h1 := LinearPMap.adjoint_isFormalAdjoint hH.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hH] at h1
    exact h1 x z
  -- the range is closed
  have hcl : IsClosed (LinearMap.range T : Set E) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨w, hw, hwz⟩ := mem_closure_iff_seq_limit.mp hz
    choose x hx using hw
    have h1 : ∀ m n, ε * ‖(x m : E) - x n‖ ≤ ‖w m - w n‖ := fun m n => by
      have h2 := h (x m - x n)
      rw [← hT, map_sub, hx, hx] at h2; exact h2
    have h2 : CauchySeq fun n => (x n : E) := by
      rw [Metric.cauchySeq_iff]
      intro η hη
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hwz.cauchySeq (ε * η) (mul_pos hε hη)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h3 := hN m hm n hn
      rw [dist_eq_norm] at h3 ⊢
      exact lt_of_mul_lt_mul_left ((h1 m n).trans_lt h3) hε.le
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h2
    have h3 : Tendsto (fun n => H (x n)) atTop (𝓝 (z + (c : ℂ) • v)) := by
      refine (hwz.add (hv.const_smul (c : ℂ))).congr fun n => ?_
      rw [← hx n, hT, sub_add_cancel]
    have h4 : (v, z + (c : ℂ) • v) ∈ H.graph := by
      have h5 : IsClosed (H.graph : Set (E × E)) := hH.isClosed
      exact h5.mem_of_tendsto (hv.prodMk_nhds h3) (Eventually.of_forall fun n => H.mem_graph (x n))
    obtain ⟨u, hu, hu2⟩ := (LinearPMap.mem_graph_iff H).mp h4
    refine ⟨u, ?_⟩
    change (u : E) = v at hu
    change H u = z + (c : ℂ) • v at hu2
    rw [hT, hu2, hu, add_sub_cancel_right]
  -- the range is dense
  have htop : LinearMap.range T = ⊤ := by
    have : CompleteSpace (LinearMap.range T) := hcl.isComplete.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro w hw
    have h1 : ∀ x : H.domain, inner ℂ ((c : ℂ) • w) (x : E) = inner ℂ w (H x) := fun x => by
      have h2 := (Submodule.mem_orthogonal' _ _).mp hw _ ⟨x, rfl⟩
      rw [hT, inner_sub_right, inner_smul_right, sub_eq_zero] at h2
      rw [inner_smul_left, Complex.conj_ofReal, h2]
    have h2 : w ∈ H.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists w ⟨_, h1⟩
    have h3 : H.adjoint ⟨w, h2⟩ = (c : ℂ) • w := LinearPMap.adjoint_apply_eq hH.dense_domain ⟨w, h2⟩ h1
    have h4 : (w, (c : ℂ) • w) ∈ H.graph := by
      rw [← LinearPMap.isSelfAdjoint_def.mp hH, ← h3]; exact H.adjoint.mem_graph ⟨w, h2⟩
    obtain ⟨u, hu, hu2⟩ := (LinearPMap.mem_graph_iff H).mp h4
    change (u : E) = w at hu
    change H u = (c : ℂ) • w at hu2
    have h5 := h u
    rw [hu2, hu, sub_self, norm_zero] at h5
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h5 hε) (norm_nonneg _))
  exact LinearMap.range_eq_top.mp htop y

/-- **Approximate eigenvectors of `A` give approximate eigenvectors of `A²`.** -/
theorem square_approx [CompleteSpace E] {A H : E →ₗ.[ℂ] E} (hA : ∀ x y : A.domain, inner ℂ (A x) (y : E) = inner ℂ (x : E) (A y)) (hH : IsSelfAdjoint H)
    (hAH : naturalComp A A = H) (k : ℝ) (h : ∀ δ > 0, ∃ ψ : A.domain, (ψ : E) ≠ 0 ∧ ‖A ψ - (k : ℂ) • (ψ : E)‖ ≤ δ * ‖(ψ : E)‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : H.domain, (u : E) ≠ 0 ∧ ‖H u - ((k ^ 2 : ℝ) : ℂ) • (u : E)‖ < ε * ‖(u : E)‖ := by
  by_contra hno
  push Not at hno
  have hb : ∀ x : H.domain, ε * ‖(x : E)‖ ≤ ‖H x - ((k ^ 2 : ℝ) : ℂ) • (x : E)‖ := fun x => by
    by_cases h0 : (x : E) = 0
    · rw [h0, norm_zero, mul_zero]; exact norm_nonneg _
    · exact hno x h0
  subst hAH
  -- the constant
  let C : ℝ := (1 + (1 + k ^ 2 / ε) / ε) + |k| / ε
  have hC : 0 < C := by positivity
  obtain ⟨ψ, h0, h1⟩ := h (1 / (2 * C)) (by positivity)
  have hp : 0 < ‖(ψ : E)‖ := norm_pos_iff.mpr h0
  obtain ⟨u, hu⟩ := surjective_of_bounded_below hH hε hb (ψ : E)
  let v : A.domain := ⟨u, naturalComp_domain_le u.2⟩
  let v' : A.domain := ⟨A v, naturalComp_apply_mem u⟩
  have e : naturalComp A A u = A v' := naturalComp_apply u
  have h2 : ‖(u : E)‖ ≤ ‖(ψ : E)‖ / ε := by
    rw [le_div_iff₀ hε, mul_comm]; have := hb u; rwa [hu] at this
  have h3 : ‖naturalComp A A u‖ ≤ ‖(ψ : E)‖ + k ^ 2 * (‖(ψ : E)‖ / ε) := by
    have h4 : naturalComp A A u = (ψ : E) + ((k ^ 2 : ℝ) : ℂ) • (u : E) := by rw [← hu, sub_add_cancel]
    rw [h4]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k)]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg k)
  have h4 : ‖A v‖ ^ 2 ≤ ‖naturalComp A A u‖ * ‖(u : E)‖ := by
    have h5 : inner ℂ (A v) (A v) = inner ℂ (naturalComp A A u) (u : E) := by rw [e]; exact (hA v' v).symm
    have h6 := congrArg (fun z : ℂ => ‖z‖) h5
    simp only [inner_self_eq_norm_sq_to_K] at h6
    have h7 : ‖((‖A v‖ : ℂ)) ^ 2‖ = ‖A v‖ ^ 2 := by rw [norm_pow, Complex.norm_real, norm_norm]
    rw [← h7]; exact h6.le.trans (norm_inner_le_norm _ _)
  have h5 : ‖A v‖ ≤ (1 + (1 + k ^ 2 / ε) / ε) * ‖(ψ : E)‖ := by
    have h6 : ‖A v‖ ^ 2 ≤ ((1 + k ^ 2 / ε) / ε) * ‖(ψ : E)‖ ^ 2 := by
      refine h4.trans ((mul_le_mul h3 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
      field_simp
    have h7 : 0 ≤ (1 + k ^ 2 / ε) / ε := by positivity
    refine le_of_sq_le_sq (h6.trans ?_) (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have h6 : ‖(ψ : E)‖ ^ 2 ≤ ‖A ψ - (k : ℂ) • (ψ : E)‖ * ‖A v + (k : ℂ) • (u : E)‖ := by
    have h7 : inner ℂ (A ψ - (k : ℂ) • (ψ : E)) (A v + (k : ℂ) • (u : E)) = inner ℂ (ψ : E) (ψ : E) := by
      have a1 : inner ℂ (A ψ) (A v) = inner ℂ (ψ : E) (naturalComp A A u) := by rw [e]; exact hA ψ v'
      have a2 : inner ℂ (A ψ) (u : E) = inner ℂ (ψ : E) (A v) := hA ψ v
      have a3 : inner ℂ (ψ : E) (ψ : E) = inner ℂ (ψ : E) (naturalComp A A u - ((k ^ 2 : ℝ) : ℂ) • (u : E)) := by rw [hu]
      rw [a3, inner_sub_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right, a1, a2,
        Complex.conj_ofReal]
      push_cast; ring
    have h8 := congrArg (fun z : ℂ => ‖z‖) h7
    simp only [inner_self_eq_norm_sq_to_K] at h8
    have h9 : ‖((‖(ψ : E)‖ : ℂ)) ^ 2‖ = ‖(ψ : E)‖ ^ 2 := by rw [norm_pow, Complex.norm_real, norm_norm]
    rw [← h9]; exact h8.ge.trans (norm_inner_le_norm _ _)
  have h7 : ‖A v + (k : ℂ) • (u : E)‖ ≤ C * ‖(ψ : E)‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h8 : |k| * ‖(u : E)‖ ≤ |k| / ε * ‖(ψ : E)‖ := (mul_le_mul_of_nonneg_left h2 (abs_nonneg k)).trans (le_of_eq (by ring))
    calc _ ≤ _ := add_le_add h5 h8
      _ = _ := by simp only [C]; ring
  have h8 := h6.trans (mul_le_mul h1 h7 (norm_nonneg _) (by positivity))
  have h9 : 1 / (2 * C) * ‖(ψ : E)‖ * (C * ‖(ψ : E)‖) = ‖(ψ : E)‖ ^ 2 / 2 := by field_simp
  rw [h9] at h8
  nlinarith [sq_pos_of_pos hp]
end Abstract

#print axioms surjective_of_bounded_below
#print axioms square_approx
end
end FCP.ApproxSpectrum
