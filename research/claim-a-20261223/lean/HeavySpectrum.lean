import HeavySpace
import FormSpectrum

/-! LOCAL CANDIDATE, not qualified. Discrete spectrum of the original charge form on the heavy sector.

`heavy` is the space of core functions built from rotation types with `N ≥ 3` (`HeavySpace`). Let `S` be its closure in `L²`, and close the charge form
`(1/16) Σ ‖Q_α f‖²` starting from `heavy`. Then this closed form has discrete spectrum on `S`: eigenspaces are finite dimensional, finitely many eigenvalues
lie below any bound, every eigenvalue is positive, and the eigenvectors span a dense subspace of `S`.

The form is closed starting from `heavy`, not from all core functions; that the two agree on `S` is not shown. Nothing about types with `λ₂ + λ₃ ≤ 2`, in
particular not a gap, and no ground state of the Hamiltonian. That `heavy` is not zero is not shown here either. -/
set_option autoImplicit false

namespace FCP.HeavySpectrum
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.SliceTypeBound FCP.FrozenForm FCP.TypeStates FCP.HeavySpace FCP.FormSpectrum

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

/-- The form domain embeds compactly, from total boundedness on `D`. -/
theorem emb_compact {V E κ : Type*} [Fintype κ] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : V →ₗ[ℂ] E) (Q : κ → Module.End ℂ V) (D : Submodule ℂ V)
    (h : TotallyBounded (e '' {f | f ∈ D ∧ ∑ α, ‖e (Q α f)‖ ^ 2 ≤ 4 ∧ ‖e f‖ ^ 2 ≤ 4})) : IsCompactOperator (emb e Q D) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (emb e Q D).toLinearMap (r := 1) one_pos).mpr ?_
  refine IsCompact.of_isClosed_subset (h.closure.isCompact_of_isClosed isClosed_closure) isClosed_closure (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨k, hk, rfl⟩
  have hk1 : ‖(k : FormSpectrum.Graph E κ)‖ < 2 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hk) one_lt_two
  refine Metric.mem_closure_iff.mpr fun δ hδ => ?_
  obtain ⟨g, ⟨f, hf, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp k.2 (min δ (2 - ‖(k : FormSpectrum.Graph E κ)‖)) (lt_min hδ (by linarith))
  have h1 : ‖lift e Q f‖ ≤ 2 := by
    have h2 := norm_le_norm_add_norm_sub (k : FormSpectrum.Graph E κ) (lift e Q f)
    rw [← dist_eq_norm] at h2
    linarith [hg.trans_le (min_le_right _ _)]
  have h3 : ‖e f‖ ^ 2 + ∑ α, ‖e (Q α f)‖ ^ 2 ≤ 4 := by
    have h4 : ‖lift e Q f‖ ^ 2 = ‖e f‖ ^ 2 + ∑ α, ‖e (Q α f)‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]; rfl
    rw [← h4]; nlinarith [norm_nonneg (lift e Q f)]
  have h5 : 0 ≤ ∑ α, ‖e (Q α f)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨e f, ⟨f, ⟨hf, by linarith [sq_nonneg ‖e f‖], by linarith⟩, rfl⟩, lt_of_le_of_lt ?_ (hg.trans_le (min_le_left _ _))⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact PiLp.norm_apply_le ((k : FormSpectrum.Graph E κ) - lift e Q f) none

attribute [local irreducible] FCP.CoreRotation.rotation in
/-- **Heavy core functions are orthogonal to weakly invariant vectors.** -/
theorem heavy_orthogonal {o i a b a' b' : Fin 9} {f : SmoothCore 2} (hf : f ∈ heavy o i a b a' b') {v : FullL2 2}
    (hv : ∀ j k : Fin 9, ∀ φ : SmoothCore 2, inner ℂ (coreToL2 (rot M j k φ)) v = (0 : ℂ)) : inner ℂ (coreToL2 f) v = (0 : ℂ) := by
  obtain ⟨W, ⟨hfin, hW, hL⟩, hfW⟩ := hf
  let R : Submodule ℂ (SmoothCore 2) := Submodule.span ℂ {g | ∃ j k, ∃ w ∈ W, g = rot M j k w}
  have hRW : R ≤ W := Submodule.span_le.mpr fun g ⟨j, k, w, hw, h⟩ => by rw [h]; exact hW j k trivial trivial w hw
  have : FiniteDimensional ℂ R := Submodule.finiteDimensional_of_le hRW
  let P : Submodule ℂ (FullL2 2) := R.map coreToL2
  have : FiniteDimensional ℂ P := Module.Finite.map _ _
  let U : Submodule ℂ (SmoothCore 2) := W ⊓ Pᗮ.comap coreToL2
  have hUJ : ∀ j k, ∀ g ∈ U, rot M j k g = 0 := fun j k g hg => by
    have h1 : inner ℂ (coreToL2 (rot M j k (rot M j k g))) (coreToL2 g) = (0 : ℂ) :=
      hg.2 _ ⟨_, Submodule.subset_span ⟨j, k, rot M j k g, hW j k trivial trivial g hg.1, rfl⟩, rfl⟩
    rw [rot_symmetric] at h1
    exact coreToL2_injective (by rw [inner_self_eq_zero.mp h1, map_zero])
  have hU : U = ⊥ := by
    by_contra h0
    obtain ⟨w, hw, hw0, -, N, hN, -, -, h4⟩ := hL U inf_le_left (fun j k _ _ g hg => by rw [hUJ j k g hg]; exact U.zero_mem) h0
    rw [hUJ a b w hw, hUJ a' b' w hw, add_zero] at h4
    rcases smul_eq_zero.mp h4.symm with h | h
    · have : N = 0 := by exact_mod_cast h
      linarith
    · exact hw0 h
  obtain ⟨g, hg, h1⟩ := (P.orthogonalProjectionOnto (coreToL2 f)).2
  have h2 : f - g ∈ U := ⟨W.sub_mem hfW (hRW hg), by
    change coreToL2 (f - g) ∈ Pᗮ
    rw [map_sub, h1]; exact P.sub_starProjection_mem_orthogonal (coreToL2 f)⟩
  rw [hU, Submodule.mem_bot, sub_eq_zero] at h2
  rw [h2]
  refine Submodule.span_induction (p := fun g _ => inner ℂ (coreToL2 g) v = (0 : ℂ)) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨j, k, w, -, rfl⟩; exact hv j k w
  · rw [map_zero, inner_zero_left]
  · intro x y _ _ hx hy; rw [map_add, inner_add_left, hx, hy, add_zero]
  · intro c x _ hx; rw [map_smul, inner_smul_left, hx, mul_zero]

attribute [local irreducible] FCP.CoreRotation.rotation in
/-- **Positivity on the heavy space.** -/
theorem heavy_positive {o i a b a' b' : Fin 9} (hax : Axes o a b a' b') (hio : i ≠ o) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f ∈ heavy o i a b a' b', ε * ‖coreToL2 f‖ ^ 2 ≤ (M).coreForm f := by
  suffices h : ∃ ε : ℝ, 0 < ε ∧ ∀ f ∈ heavy o i a b a' b', ‖coreToL2 f‖ = 1 → ε ≤ (M).coreForm f by
    obtain ⟨ε, hε, h⟩ := h
    refine ⟨ε, hε, fun f hf => ?_⟩
    by_cases h0 : ‖coreToL2 f‖ = 0
    · rw [h0]; simpa using (M).coreForm_nonneg f
    · have hp : 0 < ‖coreToL2 f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 := h (((‖coreToL2 f‖⁻¹ : ℝ) : ℂ) • f) (Submodule.smul_mem _ _ hf) (by
        rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0])
      rw [FCP.HeavyPositivity.coreForm_smul, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
      exact h1
  by_contra hcon
  push Not at hcon
  choose f h1 h2 h3 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hq : Tendsto (fun n => (M).coreForm (f n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (M).coreForm_nonneg _) (fun n => (h3 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hcomp := (heavy_totallyBounded hax hio 1 1).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨v, -, s, hs, hv⟩ := hcomp.tendsto_subseq (x := fun n => coreToL2 (f n)) fun n => subset_closure
    ⟨f n, ⟨h1 n, (h3 n).le.trans (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]), by rw [← coreToL2_norm_sq, h2 n]⟩, rfl⟩
  have hinv : ∀ j k : Fin 9, ∀ φ : SmoothCore 2, inner ℂ (coreToL2 (rot M j k φ)) v = (0 : ℂ) := fun j k φ => by
    by_cases hjk : j = k
    · have h5 := (FCP.FrameField.rot_rotations M).anti j j
      have h6 : (2 : ℂ) • rot M j j = 0 := by rw [two_smul]; nth_rewrite 1 [h5]; exact neg_add_cancel _
      rw [← hjk, (smul_eq_zero.mp h6).resolve_left two_ne_zero, LinearMap.zero_apply, map_zero, inner_zero_left]
    · have a := FCP.LocalAngularDomain.bounded_weak_rotation M hjk f 1 (fun n => (h2 n).le) hq φ
      rw [rot_eq _ hjk]
      exact tendsto_nhds_unique (Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds hv) (a.comp hs.tendsto_atTop)
  have h4 : inner ℂ v v = (0 : ℂ) := by
    refine tendsto_nhds_unique (hv.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))) ?_
    exact (tendsto_const_nhds (x := (0 : ℂ))).congr fun n => (heavy_orthogonal (h1 (s n)) hinv).symm
  have h5 : Tendsto (fun n => ‖coreToL2 (f (s n))‖) atTop (𝓝 ‖v‖) := hv.norm
  rw [inner_self_eq_zero.mp h4, norm_zero] at h5
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) (h5.congr fun n => h2 (s n)))

/-- The charges on the core, as endomorphisms. -/
def charges : SpinIndex → Module.End ℂ (SmoothCore 2) := fun α => (M).charge α

/-- Eigenvectors, with eigenvalue `l`, of the charge form closed from the heavy core functions. -/
def eigenspace (o i a b a' b' : Fin 9) (l : ℝ) : Submodule ℂ (FullL2 2) := eig (coreToL2 (N := 2)) charges (heavy o i a b a' b') l

section
variable {o i a b a' b' : Fin 9}

theorem embedding_compact (hax : Axes o a b a' b') (hio : i ≠ o) : IsCompactOperator (emb (coreToL2 (N := 2)) charges (heavy o i a b a' b')) := by
  refine emb_compact _ _ _ ((heavy_totallyBounded hax hio 1 2).subset ?_)
  rintro _ ⟨f, ⟨h1, h2, h3⟩, rfl⟩
  refine ⟨f, ⟨h1, ?_, ?_⟩, rfl⟩
  · have h4 : (M).coreForm f = 1 / 16 * ∑ α : SpinIndex, ‖coreToL2 (charges α f)‖ ^ 2 := rfl
    rw [h4]; linarith
  · rw [← coreToL2_norm_sq]; linarith

/-- **Discrete spectrum on the heavy sector.** -/
theorem heavy_spectrum (hax : Axes o a b a' b') (hio : i ≠ o) :
    (∀ l, FiniteDimensional ℂ (eigenspace o i a b a' b' l)) ∧ (∀ L : ℝ, {l : ℝ | l ≤ L ∧ eigenspace o i a b a' b' l ≠ ⊥}.Finite) ∧
    (⨆ l : ℝ, eigenspace o i a b a' b' l).topologicalClosure = ((heavy o i a b a' b').map coreToL2).topologicalClosure :=
  have hc := embedding_compact hax hio
  ⟨eig_finite hc, eig_discrete hc, eig_complete hc⟩

/-- **The eigenvalues are bounded below by a positive constant.** -/
theorem heavy_eigenvalue_pos (hax : Axes o a b a' b') (hio : i ≠ o) : ∃ ε : ℝ, 0 < ε ∧ ∀ l, eigenspace o i a b a' b' l ≠ ⊥ → ε ≤ l := by
  obtain ⟨ε, hε, h⟩ := heavy_positive hax hio
  exact ⟨ε, hε, fun l hl => eig_ge h hl⟩
end

#print axioms emb_compact
#print axioms heavy_orthogonal
#print axioms heavy_positive
#print axioms heavy_eigenvalue_pos
#print axioms embedding_compact
#print axioms heavy_spectrum
end
end FCP.HeavySpectrum
