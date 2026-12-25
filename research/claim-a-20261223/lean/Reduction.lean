import Mathlib

/-! LOCAL CANDIDATE, not qualified. Subspaces that reduce a closed symmetric operator.

Let `T` be closed and symmetric, and let `W` be a subspace on which `T - s` can be solved for `s = ±i`. Then the closure of `W` reduces `T`: the orthogonal projection maps the domain of `T` to itself
and commutes with `T`, and `W` is a core for the part of `T` in the closure of `W`. -/
set_option autoImplicit false

namespace FCP.Reduction
noncomputable section
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ.[ℂ] E} {W : Submodule ℂ E}

/-- `T - s` can be solved inside `W`. -/
def Solves (T : E →ₗ.[ℂ] E) (W : Submodule ℂ E) (s : ℂ) : Prop := ∀ y ∈ W, ∃ u : T.domain, (u : E) ∈ W ∧ T u - s • (u : E) = y

theorem norm_le (hs : ∀ x y : T.domain, inner ℂ (T x) (y : E) = inner ℂ (x : E) (T y)) (u : T.domain) : ‖(u : E)‖ ≤ ‖T u - Complex.I • (u : E)‖ := by
  by_cases h0 : ‖(u : E)‖ = 0
  · rw [h0]; exact norm_nonneg _
  have h1 : (inner ℂ (T u) (u : E)).im = 0 := by
    have h2 := hs u u
    rw [← inner_conj_symm (u : E) (T u)] at h2
    have h3 := congrArg Complex.im h2
    rw [Complex.conj_im] at h3; linarith
  have h2 : (inner ℂ (T u - Complex.I • (u : E)) (u : E)).im = ‖(u : E)‖ ^ 2 := by
    rw [inner_sub_left, inner_smul_left, Complex.sub_im, h1, inner_self_eq_norm_sq_to_K, Complex.conj_I]
    simp [← Complex.ofReal_pow]
  have h3 : ‖(u : E)‖ ^ 2 ≤ ‖T u - Complex.I • (u : E)‖ * ‖(u : E)‖ := by
    rw [← h2]; exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _))
  rw [pow_two] at h3
  exact le_of_mul_le_mul_right h3 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- **Reduction.** The part of `u` in the closure of `W` is in the domain, its image is the part of `T u`, and it is a graph limit of vectors of `W`. -/
theorem reduce [CompleteSpace E] (hc : IsClosed (T.graph : Set (E × E))) (hs : ∀ x y : T.domain, inner ℂ (T x) (y : E) = inner ℂ (x : E) (T y))
    (h1 : Solves T W Complex.I) (h2 : Solves T W (-Complex.I)) (u : T.domain) :
    ∃ u' : T.domain, (u' : E) ∈ W.topologicalClosure ∧ (u : E) - u' ∈ Wᗮ ∧ T u' ∈ W.topologicalClosure ∧ T u - T u' ∈ Wᗮ ∧
      ∃ w : ℕ → T.domain, (∀ n, (w n : E) ∈ W) ∧ Tendsto (fun n => (w n : E)) atTop (𝓝 (u' : E)) ∧ Tendsto (fun n => T (w n)) atTop (𝓝 (T u')) := by
  have : CompleteSpace W.topologicalClosure := W.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨p, hp, q, hq, hz⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W.topologicalClosure) (T u - Complex.I • (u : E))
  rw [Submodule.orthogonal_closure] at hq
  obtain ⟨y, hy, hyp⟩ := mem_closure_iff_seq_limit.mp (show p ∈ closure (W : Set E) from hp)
  choose w hw hwy using fun n => h1 (y n) (hy n)
  have h3 : ∀ m n, ‖(w m : E) - w n‖ ≤ ‖y m - y n‖ := fun m n => by
    have h4 := norm_le hs (w m - w n)
    rw [LinearPMap.map_sub] at h4
    have e : T (w m) - T (w n) - Complex.I • ((w m - w n : T.domain) : E) = y m - y n := by
      rw [← hwy m, ← hwy n]; push_cast; module
    rw [e] at h4; exact h4
  have h4 : CauchySeq fun n => (w n : E) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hyp.cauchySeq η hη
    refine ⟨N, fun m hm n hn => ?_⟩
    have h5 := hN m hm n hn
    rw [dist_eq_norm] at h5 ⊢
    exact (h3 m n).trans_lt h5
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete h4
  have h5 : Tendsto (fun n => T (w n)) atTop (𝓝 (p + Complex.I • v)) :=
    (hyp.add (hv.const_smul Complex.I)).congr fun n => by rw [← hwy n, sub_add_cancel]
  have h6 : (v, p + Complex.I • v) ∈ T.graph := hc.mem_of_tendsto (hv.prodMk_nhds h5) (Eventually.of_forall fun n => T.mem_graph (w n))
  obtain ⟨u', rfl, hu'⟩ := (LinearPMap.mem_graph_iff T).mp h6
  have h7 : (u' : E) ∈ W.topologicalClosure := mem_closure_of_tendsto hv (Eventually.of_forall hw)
  have h8 : T (u - u') - Complex.I • ((u - u' : T.domain) : E) = q := by
    rw [LinearPMap.map_sub, hu']; push_cast
    have : q = T u - Complex.I • (u : E) - p := by rw [hz, add_sub_cancel_left]
    rw [this]; module
  have h9 : ((u - u' : T.domain) : E) ∈ Wᗮ := (Submodule.mem_orthogonal _ _).mpr fun x hx => by
    obtain ⟨x', hx', rfl⟩ := h2 x hx
    have h10 : inner ℂ (x' : E) (T (u - u') - Complex.I • ((u - u' : T.domain) : E)) = 0 := by rw [h8]; exact (Submodule.mem_orthogonal _ _).mp hq _ hx'
    rw [inner_sub_right, inner_smul_right] at h10
    rw [inner_sub_left, inner_smul_left, hs, map_neg, Complex.conj_I, neg_neg]
    exact h10
  refine ⟨u', h7, by simpa using h9, ?_, ?_, w, hw, hv, by rw [hu']; exact h5⟩
  · rw [hu']; exact Submodule.add_mem _ hp (Submodule.smul_mem _ _ h7)
  · have h10 : T u - T u' = q + Complex.I • ((u - u' : T.domain) : E) := by rw [← h8, LinearPMap.map_sub]; module
    rw [h10]; exact Submodule.add_mem _ hq (Submodule.smul_mem _ _ h9)

/-- A vector of the closure is its own part. -/
theorem eq_part {u u' : E} (h : u ∈ W.topologicalClosure) (h' : u' ∈ W.topologicalClosure) (ho : u - u' ∈ Wᗮ) : u = u' := by
  rw [← Submodule.orthogonal_closure] at ho
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp ho _ (Submodule.sub_mem _ h h')))

theorem solves_of_iSup {ι : Type*} {P : ι → Submodule ℂ E} {s : ℂ} (h : ∀ i, Solves T (P i) s) : Solves T (⨆ i, P i) s := fun y hy => by
  induction hy using Submodule.iSup_induction' with
  | mem i x hx => obtain ⟨u, h1, h2⟩ := h i x hx; exact ⟨u, Submodule.mem_iSup_of_mem i h1, h2⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, h1, h2⟩ := hx
    obtain ⟨v, h3, h4⟩ := hy
    exact ⟨u + v, Submodule.add_mem _ h1 h3, by rw [LinearPMap.map_add, ← h2, ← h4]; push_cast; module⟩

#print axioms reduce
#print axioms solves_of_iSup
end
end FCP.Reduction
