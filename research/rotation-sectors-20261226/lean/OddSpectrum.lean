import OddSpace
import PhysicalSpectrum

/-! LOCAL CANDIDATE, not qualified. Obligation D6 and target O1 of `PROOF_OBLIGATION_ODD`.

`D` is the space of gauge-invariant core functions of odd type: `f` lies in a finite-dimensional rotation-stable space of core functions, every nonzero stable subspace of which contains a nonzero vector `v` with `J_87 v = ℓ v`, `ℓ` odd, killed by the raising operators and by all `J_ij` with `i, j ∉ {7, 8}`. `S` is its closure in `L²`.

`odd_spectrum`: the eigenvectors of the original self-adjoint Hamiltonian lying in `S` span a dense subspace of `S`; each eigenvalue has finite multiplicity in `S`, finitely many lie below any bound, and all are at least some `ε > 0`. That `D` is not zero is not proved here. Nothing about even `ℓ`, and no gap of the Hamiltonian. -/
set_option autoImplicit false

namespace FCP.OddSpectrum
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.SliceTypeBound FCP.TypeStates FCP.FormSpectrum FCP.HeavySpectrum FCP.HeavySplit FCP.OriginalEigenvectors FCP.PhysicalSpectrum FCP.OddSpace FCP.FiniteCore
open FCP.HeavySpace (exists_hamiltonian)

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
attribute [local irreducible] FCP.CoreRotation.rotation

/-- A vector killed by all rotations is not of odd type. -/
theorem no_invariant {N : ℕ} {J : Fin 9 → Fin 9 → Module.End ℂ (SmoothCore N)} {v : SmoothCore N} (h : OddHW J v) (h0 : ∀ j k, J j k v = 0) : v = 0 := by
  obtain ⟨ℓ, hℓ, h1⟩ := hw_eigen h
  rw [h0] at h1
  refine (smul_eq_zero.mp h1.symm).resolve_left fun h2 => ?_
  have h3 : ℓ = 0 := by exact_mod_cast h2
  rw [h3] at hℓ; exact absurd hℓ (by decide)

/-- **Odd functions are orthogonal to weakly invariant vectors.** -/
theorem odd_orthogonal {f : SmoothCore 2} (hf : f ∈ odd) {v : FullL2 2} (hv : ∀ j k : Fin 9, ∀ φ : SmoothCore 2, inner ℂ (coreToL2 (rot M j k φ)) v = (0 : ℂ)) : inner ℂ (coreToL2 f) v = (0 : ℂ) := by
  obtain ⟨W, hfin, hW, hL, hfW⟩ := hf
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
    obtain ⟨w, hw, hw0, hk⟩ := hL U inf_le_left (fun j k _ _ g hg => by rw [hUJ j k g hg]; exact U.zero_mem) h0
    exact hw0 (no_invariant ((equations_iff (rot M) w).mp hk) fun j k => hUJ j k w hw)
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

/-- **Positivity.** -/
theorem odd_positive : ∃ ε : ℝ, 0 < ε ∧ ∀ f ∈ oddPhysical, ε * ‖coreToL2 f‖ ^ 2 ≤ (M).coreForm f := by
  suffices h : ∃ ε : ℝ, 0 < ε ∧ ∀ f ∈ oddPhysical, ‖coreToL2 f‖ = 1 → ε ≤ (M).coreForm f by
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
  have hcomp := (totallyBounded 1 1).closure.isCompact_of_isClosed isClosed_closure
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
    exact (tendsto_const_nhds (x := (0 : ℂ))).congr fun n => (odd_orthogonal (h1 (s n)).1 hinv).symm
  have h5 : Tendsto (fun n => ‖coreToL2 (f (s n))‖) atTop (𝓝 ‖v‖) := hv.norm
  rw [inner_self_eq_zero.mp h4, norm_zero] at h5
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) (h5.congr fun n => h2 (s n)))

theorem compact : IsCompactOperator (emb (coreToL2 (N := 2)) charges oddPhysical) := by
  refine emb_compact _ _ _ ((totallyBounded 1 2).subset ?_)
  rintro _ ⟨f, ⟨h1, h2, h3⟩, rfl⟩
  refine ⟨f, ⟨h1, ?_, ?_⟩, rfl⟩
  · have h4 : (M).coreForm f = 1 / 16 * ∑ α : SpinIndex, ‖coreToL2 (charges α f)‖ ^ 2 := rfl
    rw [h4]; linarith
  · rw [← coreToL2_norm_sq]; linarith

set_option maxRecDepth 4096 in
/-- **The split.** A gauge-invariant core function of finite type is a gauge-invariant function of odd type plus a function orthogonal to all functions of odd type, in `L²` and for the charge form. -/
theorem odd_split {φ : SmoothCore 2} (hφ : φ ∈ fin) (hG : φ ∈ (G).invariantCore) : ∃ f ∈ oddPhysical, ∃ g : SmoothCore 2, φ = f + g ∧
    ∀ k ∈ odd, inner ℂ (coreToL2 k) (coreToL2 g) = (0 : ℂ) ∧ ∑ α, inner ℂ (coreToL2 ((M).charge α k)) (coreToL2 ((M).charge α g)) = (0 : ℂ) := by
  obtain ⟨W, h1, h2, h3⟩ := hφ
  have : FiniteDimensional ℂ (W ⊓ (G).invariantCore : Submodule ℂ (SmoothCore 2)) := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨f, hf, g, -, h4, h5⟩ := split (W := W ⊓ (G).invariantCore) coreToL2_injective rot_symmetric (equations_stable (rot M)) (equations_comm (rot M))
    odd odd_iff (fun c d _ _ w hw => ⟨h2 c d trivial trivial w hw.1, rot_invariant c d trivial trivial w hw.2⟩) ⟨h3, hG⟩
  refine ⟨f, ⟨hf.2, hf.1.2⟩, g, h4, fun k hk => ⟨h5 k hk, ?_⟩⟩
  obtain ⟨H, hH, -, -, hHr⟩ := exists_hamiltonian M
  have h6 := h5 _ (odd_map H hHr hk)
  rw [hH, map_smul, map_sum, inner_smul_left, sum_inner] at h6
  have h7 := (mul_eq_zero.mp h6).resolve_left (by simp)
  rw [← h7]
  exact Finset.sum_congr rfl fun α _ => ((M).charge_symmetric α ((M).charge α k) g).symm

/-- Eigenvectors of the restricted form are eigenvectors of the form closed from the whole gauge-invariant core. -/
theorem odd_eig_le (l : ℝ) : eig (coreToL2 (N := 2)) charges oddPhysical l ≤ eig (coreToL2 (N := 2)) charges (G).invariantCore l := by
  refine eig_le inf_le_right (fun φ hφ => ?_) l
  obtain ⟨ψ, h1, h2, h3, h4⟩ := FCP.Approximation.exists_approximation φ
  refine ⟨ψ, fun n => ?_, h3, h4⟩
  obtain ⟨f, hf, g, h5, h6⟩ := odd_split (h1 n) (h2 hφ n)
  exact ⟨f, hf, g, h5, fun k hk => h6 k hk.1⟩

/-- **Discrete, positive spectrum of the original Hamiltonian on odd types.** -/
theorem odd_spectrum : ∃ E : ℝ → Submodule ℂ (FullL2 2), (∀ l u, u ∈ E l ↔ IsEigen l u ∧ u ∈ (oddPhysical.map coreToL2).topologicalClosure) ∧
    (⨆ l, E l).topologicalClosure = (oddPhysical.map coreToL2).topologicalClosure ∧ (∀ l, FiniteDimensional ℂ (E l)) ∧ (∀ L : ℝ, {l | l ≤ L ∧ E l ≠ ⊥}.Finite) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ l, E l ≠ ⊥ → ε ≤ l := by
  have hc := compact
  obtain ⟨ε, hε, h4⟩ := odd_positive
  refine ⟨eig (coreToL2 (N := 2)) charges oddPhysical, fun l u => ?_, eig_complete hc, eig_finite hc, eig_discrete hc, ε, hε, fun l hl => eig_ge h4 hl⟩
  rw [eig_eq hc odd_eig_le l]
  exact and_congr_left fun _ => eig_iff_hamiltonian M G l u

#print axioms odd_positive
#print axioms odd_split
#print axioms odd_spectrum
end
end FCP.OddSpectrum
