import MixedAnchor
import AnchorLevels
import diagnostics.BFSSFixed52GlobalAudit

/-! LOCAL CANDIDATE, not qualified. **The transverse Gram identity for the original vector `Zp anchorRay`.** The hypotheses of `MixedAnchor` are discharged by

* `original_fixed52_unconditional_annihilation` (AJ, run 48645709860): the eight plane generators annihilate the seed;
* `AnchorLevels.field_sum` and `anchor_lowest` (RIS1): the field at the anchor, and the lowest level. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.MixedAnchorSeed
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.MixedAlgebra FCP.GramAnchor FCP.MixedType FCP.MixedAnchor FCP.BFSSFixed52 FCP.AnchorLevels Polynomial
open FCP.BFSSP3AuxHardyG18G
local notation "M" => pairedAlgebraData
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed

theorem field : IsAnchorField (FieldPowers.Y anchorRay) := fun v => by
  rw [field_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : w s = Complex.I * (Real.sqrt 2 : ℂ) * (GammaFrame.ε s : ℂ) := by
    unfold w GammaFrame.ε axisEightSign; split_ifs <;> push_cast <;> ring
  rw [e]; rfl

attribute [local irreducible] g th GammaFrame.ε GammaFrame.S planeK AnchorLevels.P FCP.BFSSFixed52Independent.originalFixed52Seed

theorem seed (i : SpaceIndex) (hi : i ≠ 8) : planeK M i s₀ = 0 := FCP.BFSSFixed52Independent.original_fixed52_unconditional_annihilation i hi

/-- An eigenvector equation from the vanishing of `(Y − e) p(Y) s`, for any real structure. -/
theorem eigen {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V] (Y : V →L[ℝ] V) (e : ℝ) (p : ℝ[X]) (s : V)
    (h : aeval Y ((X - C e) * p) s = 0) : Y (aeval Y p s) = e • aeval Y p s := by
  rw [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h
  exact sub_eq_zero.mp h

theorem lowest : FieldPowers.Y anchorRay (aeval (FieldPowers.Y anchorRay) AnchorLevels.P s₀) = (-((16 : ℝ) * (1 / Real.sqrt 2)) : ℝ) • aeval (FieldPowers.Y anchorRay) AnchorLevels.P s₀ :=
by
  have e : (-((16 : ℝ) * (1 / Real.sqrt 2)) : ℝ) = Channel.e₀ := by unfold Channel.e₀; rfl
  have h : aeval (FieldPowers.Y anchorRay) ((X - C Channel.e₀) * AnchorLevels.P) s₀ = 0 := anchor_lowest
  rw [e]
  generalize FieldPowers.Y anchorRay = Y at h ⊢
  exact eigen (V := Fermion 2) Y Channel.e₀ AnchorLevels.P s₀ h

theorem Zp_eq : aeval (FieldPowers.Y anchorRay) AnchorLevels.P s₀ = Zp anchorRay := rfl

/-- `v_ij = Σ_st Alt(γ⁸,γ^i,γ^j)_st θ⁰_s θ⁰_t Zp(anchorRay)`. -/
def v (i j : Fin 8) : Fermion 2 := vec th (g M) (Zp anchorRay) i j

/-- **`⟪v_ij, v_kl⟫ = 16 z₀² (δ_ik δ_jl − δ_il δ_jk)`** for the original vector at the source anchor. -/
theorem original_gram (i j k l : Fin 8) : inner ℂ (v i j) (v k l) = ((16 * z₀ ^ 2 : ℝ) : ℂ) * ((if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0)) :=
by
  have h := gram field seed AnchorLevels.P lowest i j k l
  rw [Zp_eq] at h; exact h

/-- **The literal multiplier `Φx` on the original vector at the anchor, arbitrary complex polarizations.** -/
theorem original_norm (m : ℕ) (z w : Fin 9 → ℂ) : ‖Φx M m z w anchorRay (Zp anchorRay)‖ ^ 2 = 16 * z₀ ^ 2 * (‖z 8‖ ^ 2) ^ (2 * m + 1) *
    ((∑ i, ‖z (up i)‖ ^ 2) * (∑ i, ‖w (up i)‖ ^ 2) - ‖∑ i, (starRingEnd ℂ) (z (up i)) * w (up i)‖ ^ 2) :=
by
  have h := multiplier_norm field seed AnchorLevels.P lowest m z w
  rw [Zp_eq] at h; exact h

/-- For `z = e₈ + i e₇`, `w = e₆ + i e₅` the squared norm is `32 z₀²`, for every `m`. -/
theorem original_norm_zw (m : ℕ) : ‖Φx M m zv wv anchorRay (Zp anchorRay)‖ ^ 2 = 32 * z₀ ^ 2 := by
  rw [original_norm, zv_wv.1, zv_wv.2]; norm_num; ring

theorem original_nonzero (m : ℕ) : Φx M m zv wv anchorRay (Zp anchorRay) ≠ 0 := fun h => by
  have e := original_norm_zw m
  rw [h, norm_zero] at e
  have := z₀_pos
  nlinarith [sq_pos_of_pos this]

#print axioms original_gram
#print axioms original_norm
#print axioms original_norm_zw
#print axioms original_nonzero
end
end FCP.MixedAnchorSeed
