import HeavyNonzero

/-! LOCAL CANDIDATE, not qualified. The heavy sector, stated with upstream objects only: a separate consumer.

`D` is the space of core functions that lie in some finite-dimensional rotation-stable space `W` of core functions, every nonzero stable subspace of which contains
a nonzero highest-weight vector with `(J_ab + J_a'b') v = N v`, `N ≥ 3`. An *eigenvector* with eigenvalue `l` is an `L²` limit `u` of functions `f_n ∈ D` for which
`Q_α f_n` converges to some `k_α`, with `(1/16) Σ ⟨k_α, Q_α g⟩ = l ⟨u, g⟩` for all `g ∈ D`.

`heavy_sector`: `D ≠ 0`; there is a smallest eigenvalue `l₀ > 0`; eigenspaces are finite dimensional; finitely many eigenvalues lie below any bound; eigenvectors
span a dense subspace of the closure of `D`. This concerns the charge form closed starting from `D`. It says nothing about types with `λ₂ + λ₃ ≤ 2`, so `l₀` is
neither a gap nor the ground-state energy of the Hamiltonian, and that eigenvectors here are eigenvectors of the full closed Hamiltonian is not shown. -/
set_option autoImplicit false

namespace FCP.HeavySector
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.ClaimA (J)
open FCP.FormSpectrum FCP.HeavySpectrum FCP.HeavySpace

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

/-- Membership in `D`, spelled out. -/
def InD (o i a b a' b' : Fin 9) (f : SmoothCore 2) : Prop := ∃ W : Submodule ℂ (SmoothCore 2), FiniteDimensional ℂ W ∧ (∀ j k, j ≠ k → ∀ g ∈ W, J j k g ∈ W) ∧
  (∀ U ≤ W, (∀ j k, j ≠ k → ∀ g ∈ U, J j k g ∈ U) → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ ∃ (w : ℂ) (N : ℝ), 3 ≤ N ∧ J o i v = w • v ∧
    (∀ k, k ≠ o → k ≠ i → J o k v = (-Complex.I) • J i k v) ∧ J a b v + J a' b' v = (N : ℂ) • v) ∧ f ∈ W

/-- Eigenvectors of the charge form closed from `D`, spelled out. -/
def IsEigenvector (D : Set (SmoothCore 2)) (l : ℝ) (u : FullL2 2) : Prop :=
  ∃ (k : SpinIndex → FullL2 2) (f : ℕ → SmoothCore 2), (∀ n, f n ∈ D) ∧ Tendsto (fun n => coreToL2 (f n)) atTop (𝓝 u) ∧
    (∀ α, Tendsto (fun n => coreToL2 ((M).charge α (f n))) atTop (𝓝 (k α))) ∧
    ∀ g ∈ D, (1 / 16 : ℂ) * ∑ α, inner ℂ (k α) (coreToL2 ((M).charge α g)) = (l : ℂ) * inner ℂ u (coreToL2 g)

theorem inD_iff {o i a b a' b' : Fin 9} (hn : [o, i, a, b, a', b'].Nodup) (f : SmoothCore 2) : f ∈ heavy o i a b a' b' ↔ InD o i a b a' b' f := by
  have e : ∀ {j k : Fin 9}, j ≠ k → FCP.SliceTypeBound.rot M j k = J j k := fun hjk => FCP.SliceTypeBound.rot_eq _ hjk
  have hz : ∀ j : Fin 9, FCP.SliceTypeBound.rot M j j = 0 := fun j => by
    have h1 := (FCP.FrameField.rot_rotations M).anti j j
    have h2 : (2 : ℂ) • FCP.SliceTypeBound.rot M j j = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have st : ∀ S : Submodule ℂ (SmoothCore 2), FCP.WeightRestriction.Stable (FCP.SliceTypeBound.rot M) (fun _ => True) S ↔ ∀ j k, j ≠ k → ∀ g ∈ S, J j k g ∈ S :=
    fun S => ⟨fun h j k hjk g hg => by rw [← e hjk]; exact h j k trivial trivial g hg, fun h j k _ _ g hg => by
      by_cases hjk : j = k
      · rw [hjk, hz, LinearMap.zero_apply]; exact S.zero_mem
      · rw [e hjk]; exact h j k hjk g hg⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨oi, oa, ob, oa', ob'⟩, ⟨ia, ib, ia', ib'⟩, ⟨ab, aa', ab'⟩, ⟨ba', bb'⟩, a'b'⟩ := hn
  have hw : ∀ v, HW o i a b a' b' v ↔ ∃ (w : ℂ) (N : ℝ), 3 ≤ N ∧ J o i v = w • v ∧
      (∀ k, k ≠ o → k ≠ i → J o k v = (-Complex.I) • J i k v) ∧ J a b v + J a' b' v = (N : ℂ) • v := fun v => by
    unfold HW
    rw [e oi, e ab, e a'b']
    refine exists_congr fun w => exists_congr fun N => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
    exact forall_congr' fun k => forall_congr' fun h1 => forall_congr' fun h2 => by rw [e (Ne.symm h1), e (Ne.symm h2)]
  constructor
  · rintro ⟨W, ⟨h1, h2, h3⟩, hf⟩
    exact ⟨W, h1, (st W).mp h2, fun U hU hs h0 => by
      obtain ⟨v, hv, hv0, h⟩ := h3 U hU ((st U).mpr hs) h0
      exact ⟨v, hv, hv0, (hw v).mp h⟩, hf⟩
  · rintro ⟨W, h1, h2, h3, hf⟩
    exact ⟨W, ⟨h1, (st W).mpr h2, fun U hU hs h0 => by
      obtain ⟨v, hv, hv0, h⟩ := h3 U hU ((st U).mp hs) h0
      exact ⟨v, hv, hv0, (hw v).mpr h⟩⟩, hf⟩

theorem eigenspace_iff (o i a b a' b' : Fin 9) (l : ℝ) (u : FullL2 2) : u ∈ eigenspace o i a b a' b' l ↔ IsEigenvector (heavy o i a b a' b') l u :=
  eig_iff_seq (e := coreToL2 (N := 2)) (Q := charges) (D := heavy o i a b a' b') l u

/-- **The heavy sector of the original charge form.** -/
theorem heavy_sector (o i a b a' b' : Fin 9) (hn : [o, i, a, b, a', b'].Nodup) : ∃ D : Submodule ℂ (SmoothCore 2),
    (∀ f, f ∈ D ↔ InD o i a b a' b' f) ∧ D ≠ ⊥ ∧ ∃ E : ℝ → Submodule ℂ (FullL2 2), (∀ l u, u ∈ E l ↔ IsEigenvector D l u) ∧
      (∃ l₀ : ℝ, 0 < l₀ ∧ E l₀ ≠ ⊥ ∧ ∀ l, E l ≠ ⊥ → l₀ ≤ l) ∧ (∀ l, FiniteDimensional ℂ (E l)) ∧ (∀ L : ℝ, {l | l ≤ L ∧ E l ≠ ⊥}.Finite) ∧
      (⨆ l, E l).topologicalClosure = (D.map coreToL2).topologicalClosure := by
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hn'
  obtain ⟨⟨oi, oa, ob, oa', ob'⟩, -, ⟨ab, aa', ab'⟩, ⟨ba', bb'⟩, a'b'⟩ := hn'
  have hax : FCP.FrozenForm.Axes o a b a' b' := ⟨by simp [oa, ob, oa', ob', ab, aa', ab', ba', bb', a'b']⟩
  have h0 := FCP.HeavyNonzero.heavy_ne_bot hn
  obtain ⟨h1, h2, h3⟩ := heavy_spectrum hax (Ne.symm oi)
  obtain ⟨ε, hε, h4⟩ := heavy_eigenvalue_pos hax (Ne.symm oi)
  refine ⟨heavy o i a b a' b', inD_iff hn, h0, eigenspace o i a b a' b', eigenspace_iff o i a b a' b', ?_, h1, h2, h3⟩
  -- some eigenvalue exists, because the sector is not zero
  have h5 : ∃ l, eigenspace o i a b a' b' l ≠ ⊥ := by
    by_contra hno
    push Not at hno
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have h6 : coreToL2 f ∈ (⨆ l : ℝ, eigenspace o i a b a' b' l).topologicalClosure := by
      rw [h3]; exact Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hf)
    have h7 : (⨆ l : ℝ, eigenspace o i a b a' b' l) = ⊥ := by simp only [hno, iSup_bot]
    rw [h7, (Submodule.closed_of_finiteDimensional (⊥ : Submodule ℂ (FullL2 2))).submodule_topologicalClosure_eq, Submodule.mem_bot] at h6
    exact hf0 (FCP.TypeStates.coreToL2_injective (by rw [h6, map_zero]))
  obtain ⟨L, hL⟩ := h5
  obtain ⟨l₀, ⟨hl1, hl2⟩, hmin⟩ := Set.exists_min_image _ id (h2 L) ⟨L, le_refl L, hL⟩
  refine ⟨l₀, lt_of_lt_of_le hε (h4 l₀ hl2), hl2, fun l hl => ?_⟩
  by_cases h8 : l ≤ L
  · exact hmin l ⟨h8, hl⟩
  · exact hl1.trans (not_le.mp h8).le

#print axioms inD_iff
#print axioms eigenspace_iff
#print axioms heavy_sector
end
end FCP.HeavySector
