import TypeStates

/-! LOCAL CANDIDATE, not qualified. The linear bound stated only with the upstream objects: the smooth core, the charge form `coreForm` and the
rotation generators `J_jk = CoreRotation.rotation`. A separate consumer, so that the statement can be read and checked without our helper definitions.

`W` is finite dimensional and stable under all `J_jk`. Every nonzero stable subspace of `W` contains a nonzero highest-weight vector with
`(J_ab + J_a'b') v = N v`. For constituents of highest weight `λ` this is `N = λ₂ + λ₃` (classical, not formalised). For `N ≥ 3`:
`c ∫ |x| |f|² ≤ q(f) + C ∫ |f|²` on `W`, with constants independent of `W`, `N` and the axes.
Not a gap, not an existence or uniqueness statement, and nothing about types with `λ₂ + λ₃ ≤ 2`. -/
set_option autoImplicit false

namespace FCP.ClaimA
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData

/-- `J_jk` on the original smooth core. -/
abbrev J (j k : Fin 9) : Module.End ℂ (SmoothCore 2) := FCP.CoreRotation.rotation FCP.BFSSSU2GaugeG1A.pairedAlgebraData j k

theorem claim_a : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (o i a b a' b' : Fin 9) (N : ℝ) (W : Submodule ℂ (SmoothCore 2)), [o, i, a, b, a', b'].Nodup → 3 ≤ N →
    FiniteDimensional ℂ W → (∀ j k, j ≠ k → ∀ f ∈ W, J j k f ∈ W) →
    (∀ U ≤ W, (∀ j k, j ≠ k → ∀ f ∈ U, J j k f ∈ U) → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ (∃ w : ℂ, J o i v = w • v) ∧
      (∀ k, k ≠ o → k ≠ i → J o k v = (-Complex.I) • J i k v) ∧ J a b v + J a' b' v = (N : ℂ) • v) →
    ∀ f ∈ W, c * (∫ x, ‖x‖ * ‖f x‖ ^ 2) ≤ FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm f + C * ∫ x, ‖f x‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := FCP.TypeStates.level_bound
  refine ⟨c, C, hc, hC, fun o i a b a' b' N W hn hN hfin hW hL f hf => ?_⟩
  have e : ∀ {j k : Fin 9}, j ≠ k → FCP.SliceTypeBound.rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData j k = J j k := fun hjk => FCP.SliceTypeBound.rot_eq _ hjk
  have hz : ∀ j : Fin 9, FCP.SliceTypeBound.rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData j j = 0 := fun j => by
    have h1 := (FCP.FrameField.rot_rotations FCP.BFSSSU2GaugeG1A.pairedAlgebraData).anti j j
    have h2 : (2 : ℂ) • FCP.SliceTypeBound.rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData j j = 0 := by
      rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨oi, oa, ob, oa', ob'⟩, ⟨ia, ib, ia', ib'⟩, ⟨ab, aa', ab'⟩, ⟨ba', bb'⟩, a'b'⟩ := hn
  refine h o i a b a' b' N W ⟨by simp [oa, ob, oa', ob', ab, aa', ab', ba', bb', a'b']⟩ (Ne.symm oi) hN hfin (fun j k _ _ g hg => ?_) (fun U hU hs h0 => ?_) f hf
  · by_cases hjk : j = k
    · rw [hjk, hz, LinearMap.zero_apply]; exact W.zero_mem
    · rw [e hjk]; exact hW j k hjk g hg
  · obtain ⟨v, hv, h1, h2, h3, h4⟩ := hL U hU (fun j k hjk g hg => by rw [← e hjk]; exact hs j k trivial trivial g hg) h0
    refine ⟨v, hv, h1, by rw [e oi]; exact h2, fun k h5 h6 => ?_, by rw [e ab, e a'b']; exact h4⟩
    rw [e (Ne.symm h5), e (Ne.symm h6)]; exact h3 k h5 h6

#print axioms claim_a
end
end FCP.ClaimA
