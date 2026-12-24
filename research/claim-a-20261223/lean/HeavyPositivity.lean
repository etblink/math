import LowEnergy
import LocalAngularDomain

/-! LOCAL CANDIDATE, not qualified. The charge form is bounded below by a positive multiple of the norm on core states with `λ₂ + λ₃ ≥ 3`.

There is `ε > 0` with `ε ∫ |f|² ≤ q(f)` for every heavy `f` (`LowEnergy.Heavy`), the same `ε` for all such rotation types. Proof: normalised heavy states with
energy tending to zero would have a limit in norm, by compactness. The limit is orthogonal to the range of every rotation generator. A heavy state lies in
that range, because its space `W` contains no invariant vector. So the states are orthogonal to their own limit.
`ε` is not computed. Nothing is said about `λ₂ + λ₃ ≤ 2`, in particular the rotation-invariant sector. So this is not a spectral gap of the
Hamiltonian, and says nothing about existence or uniqueness of a ground state. -/
set_option autoImplicit false

namespace FCP.HeavyPositivity
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.ClaimA FCP.LowEnergy

attribute [local irreducible] FCP.CoreRotation.rotation

/-- Orthogonal to the range of every rotation generator. -/
def WeaklyInvariant (v : FullL2 2) : Prop := ∀ j k : Fin 9, j ≠ k → ∀ φ : SmoothCore 2, inner ℂ (coreToL2 (J j k φ)) v = (0 : ℂ)

/-- **Heavy states are orthogonal to weakly invariant vectors.** -/
theorem heavy_orthogonal {f : SmoothCore 2} (hf : Heavy f) {v : FullL2 2} (hv : WeaklyInvariant v) : inner ℂ (coreToL2 f) v = (0 : ℂ) := by
  obtain ⟨o, i, a, b, a', b', N, W, hn, hN, hfin, hW, hL, hfW⟩ := hf
  -- `R`, the span of the ranges on `W`, is all of `W`
  let R : Submodule ℂ (SmoothCore 2) := Submodule.span ℂ {g | ∃ j k, j ≠ k ∧ ∃ w ∈ W, g = J j k w}
  have hRW : R ≤ W := Submodule.span_le.mpr fun g ⟨j, k, hjk, w, hw, h⟩ => by rw [h]; exact hW j k hjk w hw
  have : FiniteDimensional ℂ R := Submodule.finiteDimensional_of_le hRW
  let P : Submodule ℂ (FullL2 2) := R.map coreToL2
  have : FiniteDimensional ℂ P := Module.Finite.map _ _
  let U : Submodule ℂ (SmoothCore 2) := W ⊓ Pᗮ.comap coreToL2
  have hUJ : ∀ j k, j ≠ k → ∀ g ∈ U, J j k g = 0 := fun j k hjk g hg => by
    have h1 : inner ℂ (coreToL2 (J j k (J j k g))) (coreToL2 g) = (0 : ℂ) :=
      hg.2 _ ⟨_, Submodule.subset_span ⟨j, k, hjk, J j k g, hW j k hjk g hg.1, rfl⟩, rfl⟩
    have h2 : inner ℂ (coreToL2 (J j k (J j k g))) (coreToL2 g) = inner ℂ (coreToL2 (J j k g)) (coreToL2 (J j k g)) :=
      FCP.MultiplierSize.rotation_symmetric _ hjk (J j k g) g
    rw [h2] at h1
    exact FCP.TypeStates.coreToL2_injective (by rw [inner_self_eq_zero.mp h1, map_zero])
  have hU : U = ⊥ := by
    by_contra h0
    obtain ⟨w, hw, hw0, -, -, h4⟩ := hL U inf_le_left (fun j k hjk g hg => by rw [hUJ j k hjk g hg]; exact U.zero_mem) h0
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hn
    obtain ⟨-, -, ⟨hab, -, -⟩, -, hab'⟩ := hn
    rw [hUJ a b hab w hw, hUJ a' b' hab' w hw, add_zero] at h4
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
  · rintro _ ⟨j, k, hjk, w, -, rfl⟩; exact hv j k hjk w
  · rw [map_zero, inner_zero_left]
  · intro x y _ _ hx hy; rw [map_add, inner_add_left, hx, hy, add_zero]
  · intro c x _ hx; rw [map_smul, inner_smul_left, hx, mul_zero]

theorem heavy_smul {f : SmoothCore 2} (hf : Heavy f) (c : ℂ) : Heavy (c • f) := by
  obtain ⟨o, i, a, b, a', b', N, W, hn, hN, hfin, hW, hL, hfW⟩ := hf
  exact ⟨o, i, a, b, a', b', N, W, hn, hN, hfin, hW, hL, W.smul_mem c hfW⟩

theorem coreForm_smul (c : ℝ) (f : SmoothCore 2) : FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm ((c : ℂ) • f) =
    c ^ 2 * FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm f := by
  unfold coreForm
  simp only [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  ring

/-- **Positivity on all types with `λ₂ + λ₃ ≥ 3`**, with one constant. -/
theorem heavy_positive : ∃ ε : ℝ, 0 < ε ∧ ∀ f : SmoothCore 2, Heavy f → ε * ∫ x, ‖f x‖ ^ 2 ≤ FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm f := by
  -- normalised version
  suffices h : ∃ ε : ℝ, 0 < ε ∧ ∀ f : SmoothCore 2, Heavy f → ‖coreToL2 f‖ = 1 → ε ≤ FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm f by
    obtain ⟨ε, hε, h⟩ := h
    refine ⟨ε, hε, fun f hf => ?_⟩
    rw [← coreToL2_norm_sq]
    by_cases h0 : ‖coreToL2 f‖ = 0
    · rw [h0]; simpa using FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm_nonneg f
    · have hp : 0 < ‖coreToL2 f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 := h (((‖coreToL2 f‖⁻¹ : ℝ) : ℂ) • f) (heavy_smul hf _) (by
        rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0])
      rw [coreForm_smul, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
      exact h1
  by_contra hcon
  push Not at hcon
  choose f h1 h2 h3 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hq : Tendsto (fun n => FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm (f n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm_nonneg _) (fun n => (h3 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  -- a limit in norm
  have hcomp : IsCompact (closure (coreToL2 '' {f : SmoothCore 2 | Heavy f ∧ FCP.BFSSSU2GaugeG1A.pairedAlgebraData.coreForm f ≤ 1 ∧ ∫ x, ‖f x‖ ^ 2 ≤ 1 ^ 2})) :=
    (heavy_totallyBounded 1 1).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨v, -, s, hs, hv⟩ := hcomp.tendsto_subseq (x := fun n => coreToL2 (f n)) fun n => subset_closure
    ⟨f n, ⟨h1 n, (h3 n).le.trans (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]), by rw [← coreToL2_norm_sq, h2 n]⟩, rfl⟩
  have hinv : WeaklyInvariant v := fun j k hjk φ => by
    have a := FCP.LocalAngularDomain.bounded_weak_rotation FCP.BFSSSU2GaugeG1A.pairedAlgebraData hjk f 1 (fun n => (h2 n).le) hq φ
    exact tendsto_nhds_unique ((tendsto_const_nhds (x := coreToL2 (J j k φ))).inner (𝕜 := ℂ) hv) (a.comp hs.tendsto_atTop)
  -- the states are orthogonal to their limit, and converge to it
  have h4 : inner ℂ v v = (0 : ℂ) := by
    refine tendsto_nhds_unique (hv.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))) ?_
    exact (tendsto_const_nhds (x := (0 : ℂ))).congr fun n => (heavy_orthogonal (h1 (s n)) hinv).symm
  have h5 : Tendsto (fun n => ‖coreToL2 (f (s n))‖) atTop (𝓝 ‖v‖) := hv.norm
  rw [inner_self_eq_zero.mp h4, norm_zero] at h5
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) (h5.congr fun n => h2 (s n)))

#print axioms heavy_orthogonal
#print axioms heavy_positive
end
end FCP.HeavyPositivity
