import InvariantSpectrum
import ShellLower
import MixedFamily

/-! LOCAL CANDIDATE, not qualified. **Escaping approximate eigenvectors of mixed type, by the direct Hamiltonian residual.**

`f = Ψ k L`, `u = Φ M m zv wv f`, `H₀` the original paired SU(2) Hamiltonian on physical states. On every far good shell `L`
`‖(H₀ − k²/2) u‖ ≤ (C/√L) ‖u‖`, `u ≠ 0`, `C` independent of `L` (`residual_ratio`). `mixed_witness` states it for the operator `H₀` and any `E ≥ 0`.

The lower bound is `ShellLower.lower_trial` on the same shell. No first-order estimate of a charge is used. That these vectors lie in one isotypic sector is not formalized here. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.MixedResidual
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.MixedAlgebra FCP.MixedType FCP.MixedFamily FCP.FieldCommutator Finset MeasureTheory
open FCP.BFSSSU2PhysicalDomainL6H5E8BC FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSNAG0 FCP.BFSSNAG2 FCP.BFSSNAG3
open FCP.BFSSP3AuxHardyG18HBD33
local notation "M" => pairedAlgebraData
local notation "GG" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian M GG

attribute [local irreducible] th g

theorem core_value (m : ℕ) (f : SmoothCore 2) (x : Boson 2) : FullSpectrum.evalN 2 (Φ M m zv wv f) x = ∑ a, ∑ b, pm (g M) m zv wv a b x • Sy a x (Sy b x (FullSpectrum.evalN 2 f x)) := by
  have e1 : FullSpectrum.evalN 2 (Φ M m zv wv f) x = Φx M m zv wv x (f x) := Φ_apply M m zv wv f x
  have e2 : FullSpectrum.evalN 2 f x = f x := rfl
  rw [e1, e2, multiplier_eq]

/-- **The residual on the original core.** `C` and `L₁` depend on `m` and `k`, not on the shell. -/
theorem residual_core (m : ℕ) (k : ℝ) (α : SpinIndex) : ∃ C L₁ : ℝ, 0 ≤ C ∧ ∀ j : ℕ, L₁ ≤ 2 ^ (j + 3) → ShellPenalty.Good j → ∀ f : SmoothCore 2, (∀ x, f x = Invariance.Ψ k (2 ^ (j + 3)) x) → Φ M m zv wv f ∈ (GG).invariantCore →
    ‖coreToL2 ((M).charge α ((M).charge α (Φ M m zv wv f))) - ((k ^ 2 / 2 : ℝ) : ℂ) • coreToL2 (Φ M m zv wv f)‖ ^ 2 ≤ C / 2 ^ (j + 3) * ‖coreToL2 (Φ M m zv wv f)‖ ^ 2 := by
  obtain ⟨L₁, low⟩ := FCP.ShellLower.lower_trial m
  obtain ⟨C, hC, gen⟩ := final_generic (E := Fermion 2) FCP.Invariance.original_data original_values (g M) m zv wv k (FCP.ShellLower.α_pos m)
  refine ⟨C, L₁, hC, fun j hj hg f hf hu => ?_⟩
  rw [FCP.InvariantSpectrum.norm_of_values]
  exact gen j hg _ rfl (FullSpectrum.evalN 2 f) (FullSpectrum.evalN 2 (Φ M m zv wv f)) (funext hf) (core_value m f) (FullSpectrum.evalN 2 ((M).charge α ((M).charge α (Φ M m zv wv f)))) (FCP.InvariantSpectrum.square_value α hu) _ (low j hj hg k f hf)

/-- Norms on a subspace, read off in the ambient space. -/
theorem sub_bound {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {N : Submodule ℂ W} {H : N →ₗ.[ℂ] N} {E ε c : ℝ} (hε : 0 ≤ ε) (hc : c ≤ ε ^ 2) {a b : W} (ha : 0 < ‖a‖) (h : ‖b - (E : ℂ) • a‖ ^ 2 ≤ c * ‖a‖ ^ 2)
    (hu : ∃ u : H.domain, ((u : N) : W) = a ∧ ((H u : N) : W) = b) : ∃ u : H.domain, ((u : N) : W) = a ∧ 0 < ‖(u : N)‖ ∧ ‖H u - (E : ℂ) • (u : N)‖ ≤ ε * ‖(u : N)‖ := by
  obtain ⟨u, rfl, rfl⟩ := hu
  refine ⟨u, rfl, ha, (abs_le_of_sq_le_sq' ?_ (mul_nonneg hε (norm_nonneg _))).2⟩
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

/-- A shell beyond any bound, with a small constant. -/
theorem far_shell {C L₁ L₂ L₀ ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) : ∃ j : ℕ, ShellPenalty.Good j ∧ L₁ ≤ 2 ^ (j + 3) ∧ L₂ ≤ 2 ^ (j + 3) ∧ L₀ ≤ 2 ^ (j + 3) / 2 ∧ C / 2 ^ (j + 3) ≤ ε ^ 2 := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (|L₁| + |L₂| + 2 * |L₀| + C / ε ^ 2) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨j, hj, hg⟩ := Exponent.good_shell J
  have hL : (2 : ℝ) ^ J ≤ 2 ^ (j + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have q : 0 ≤ C / ε ^ 2 := by positivity
  have l1 := le_abs_self L₁; have l2 := le_abs_self L₂; have l0 := le_abs_self L₀
  have n1 := abs_nonneg L₁; have n2 := abs_nonneg L₂; have n0 := abs_nonneg L₀
  refine ⟨j, hg, by linarith, by linarith, by linarith, ?_⟩
  rw [div_le_iff₀ (by positivity), ← div_le_iff₀' (by positivity)]
  linarith

/-- The multiplier vanishes where the trial does. -/
theorem core_zero (m : ℕ) {f : SmoothCore 2} {x : Boson 2} (h : f x = 0) : Φ M m zv wv f x = 0 := by rw [Φ_apply, h, map_zero]

theorem trial_gauge {k L : ℝ} {f : SmoothCore 2} (hf : ∀ x, f x = Invariance.Ψ k L x) (a : GaugeGroup 2) (x : Boson 2) : f ((GG).boson a x) = (GG).fermion a (f x) := by rw [hf, hf, FCP.Invariance.Ψ_gauge]

theorem image_invariant (m : ℕ) {k L : ℝ} {f : SmoothCore 2} (hf : ∀ x, f x = Invariance.Ψ k L x) : Φ M m zv wv f ∈ (GG).invariantCore :=
  FCP.Approximation.mem_invariantCore _ (Φ_equivariant (GG) m zv wv (trial_gauge hf))

theorem trial_average {k L : ℝ} {f : SmoothCore 2} (hf : ∀ x, f x = Invariance.Ψ k L x) : pairedRotationHaarProjection (coreToL2 f) = coreToL2 f :=
  FCP.Invariance.average_core_of_planes fun i hi t x => by rw [hf, hf, FCP.Invariance.Ψ_plane k L i hi t x]

/-- **Approximate eigenvectors of mixed type, on the core.** -/
theorem witness_core (m : ℕ) {E : ℝ} (hE : 0 ≤ E) {ε : ℝ} (hε : 0 < ε) (L₀ : ℝ) : ∃ (L : ℝ) (f : SmoothCore 2), (∀ x, f x = Invariance.Ψ (Real.sqrt (2 * E)) L x) ∧ (∀ x, ‖x‖ ≤ L₀ → f x = 0) ∧ 0 < ‖coreToL2 (Φ M m zv wv f)‖ ∧
    ‖coreToL2 ((M).charge 0 ((M).charge 0 (Φ M m zv wv f))) - (E : ℂ) • coreToL2 (Φ M m zv wv f)‖ ^ 2 ≤ ε ^ 2 * ‖coreToL2 (Φ M m zv wv f)‖ ^ 2 := by
  obtain ⟨C, L₁, hC, res⟩ := residual_core m (Real.sqrt (2 * E)) 0
  obtain ⟨L₂, pos⟩ := FCP.ShellLower.S2a m
  obtain ⟨j, hg, h1, h2, h0, hc⟩ := far_shell (L₁ := L₁) (L₂ := L₂) (L₀ := L₀) hC hε
  have hp : (0 : ℝ) < 2 ^ (j + 3) := by positivity
  obtain ⟨f, hf⟩ := FCP.ShellLower.exists_core (Real.sqrt (2 * E)) hp
  obtain ⟨p1, p2⟩ := pos j h2 hg _ f hf
  have r := res j h1 hg f hf (image_invariant m hf)
  rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ E two_ne_zero] at r
  exact ⟨2 ^ (j + 3), f, hf, fun x hx => (hf x).trans (Trial.Φ_low _ _ _ hp (hx.trans h0)), lt_of_lt_of_le (mul_pos (mul_pos (FCP.ShellLower.cS_pos m) (pow_pos hp _)) p1) p2,
    r.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

/-- **Approximate eigenvectors of mixed type.** For every `m`, every `E ≥ 0`, every `ε > 0` and every `L₀` there is a nonzero vector `u = Φ M m zv wv f` in the domain of the original Hamiltonian, supported in
`‖x‖ ≥ L₀`, with `‖H₀ u − E u‖ ≤ ε ‖u‖`; `f` is a trial of RIS1, gauge invariant and fixed by the rotation average. -/
theorem mixed_witness (m : ℕ) {E : ℝ} (hE : 0 ≤ E) {ε : ℝ} (hε : 0 < ε) (L₀ : ℝ) : ∃ f : SmoothCore 2, f ∈ (GG).invariantCore ∧ pairedRotationHaarProjection (coreToL2 f) = coreToL2 f ∧ (∀ x, ‖x‖ ≤ L₀ → Φ M m zv wv f x = 0) ∧
    ∃ u : (H₀).domain, ((u : (GG).physicalSpace) : FullL2 2) = coreToL2 (Φ M m zv wv f) ∧ 0 < ‖(u : (GG).physicalSpace)‖ ∧ ‖H₀ u - (E : ℂ) • (u : (GG).physicalSpace)‖ ≤ ε * ‖(u : (GG).physicalSpace)‖ := by
  obtain ⟨L, f, hf, h0, p, r⟩ := witness_core m hE hε L₀
  exact ⟨f, FCP.Approximation.mem_invariantCore f (trial_gauge hf), trial_average hf, fun x hx => core_zero m (h0 x hx), sub_bound hε.le le_rfl p r (FCP.InvariantSpectrum.core_point 0 (image_invariant m hf))⟩

#print axioms residual_core
#print axioms witness_core
#print axioms mixed_witness
end
end FCP.MixedResidual
