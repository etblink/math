import FieldPowers
import TreeFunctional
import Levels
import SeedWitness
import diagnostics.BFSSFixed52PackedSeedAudit

/-! LOCAL CANDIDATE, not qualified. Obligation S3: **the channel exists**.

At `anchorRay = e₈ ⊗ e₀` the linear functional `ell` satisfies `ell (Y v) = - 8 √2 ell v` for all `v`. On the invariant fermion vector its value is `896 / √8072064`. So `ell (q(Y) s) = q (- 8 √2) ell s`, and `p(Y) s ≠ 0` for every polynomial `p` with `p (- 8 √2) ≠ 0`.

This connects the integer `896` with the original operator `Y`. No phase convention or normalisation is assumed: the binding goes through `packedAxisEight_original` (run 47691947434) and `field_eq`. -/
set_option autoImplicit false

namespace FCP.Channel
noncomputable section
open OAI OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSMSYPackedCarrier FCP.BFSSMSYPackedBilinear FCP.BFSSMSYCoefficientCarrier FCP.BFSSMSYNormalizedToggle FCP.BFSSMSYPackedMask FCP.BFSSSU2GaugeG1A FCP.TreeFunctional FCP.BFSSFixed52Independent Polynomial
open private packedAction_even packedAction_odd from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPackedBilinear

/-- Coordinates as a function of the occupied set. -/
def F : PackedCoordinates →ₗ[ℂ] (Finset (Fin 24) → ℂ) where
  toFun c A := maskReindex c A
  map_add' c d := by ext A; rw [map_add]; rfl
  map_smul' a c := by ext A; rw [map_smul]; rfl

theorem F_weighted (i : Fin 24) (w : Fin (2 ^ 24) → ℂ) (v : Finset (Fin 24) → ℂ) (c : PackedCoordinates) (hw : ∀ m, v (decodeMask m) = w m) : F (packedWeighted i w c) = act i v (F c) := by
  ext A
  change maskReindex (packedWeighted i w c) A = _
  rw [reindex_weighted i w v c hw, weightedToggle_apply]; rfl

theorem mode₁ (j : Fin 8) : colorModeEquiv (j, (1 : Fin 3)) = b₁ j := Fin.ext (by rw [FCP.SeedWitness.mode_val]; exact Nat.add_comm _ _)
theorem mode₂ (j : Fin 8) : colorModeEquiv (j, (2 : Fin 3)) = b₂ j := Fin.ext (by rw [FCP.SeedWitness.mode_val]; exact Nat.add_comm _ _)

attribute [local irreducible] L

/-- The functional on packed coordinates. -/
def ellP : PackedCoordinates →ₗ[ℂ] ℂ where
  toFun c := L 8 le_rfl ∅ (F c)
  map_add' c d := by rw [map_add, map_add]
  map_smul' a c := by rw [map_smul, map_smul]; rfl

theorem ellP_apply (c : PackedCoordinates) : ellP c = L 8 le_rfl ∅ (F c) := rfl

attribute [local irreducible] ellP

theorem F_even (j : Fin 8) (c : PackedCoordinates) : F (packedBilinear (spinPairEquiv.symm (j, (0 : Fin 2)), (1 : Fin 3)) (spinPairEquiv.symm (j, (0 : Fin 2)), (2 : Fin 3)) c) = act (b₁ j) (occupationParity (b₁ j)) (act (b₂ j) (occupationParity (b₂ j)) (F c)) := by
  unfold packedBilinear
  dsimp only
  rw [packedAction_even, packedAction_even, mode₁, mode₂]
  unfold packedEvenAction
  rw [F_weighted _ _ _ _ (evenWeight_agrees _), F_weighted _ _ _ _ (evenWeight_agrees _)]

theorem F_odd (j : Fin 8) (c : PackedCoordinates) : F (packedBilinear (spinPairEquiv.symm (j, (1 : Fin 2)), (1 : Fin 3)) (spinPairEquiv.symm (j, (1 : Fin 2)), (2 : Fin 3)) c) = act (b₁ j) (oddWeight (b₁ j)) (act (b₂ j) (oddWeight (b₂ j)) (F c)) := by
  unfold packedBilinear
  dsimp only
  rw [packedAction_odd, packedAction_odd, mode₁, mode₂]
  unfold packedOddAction
  rw [F_weighted _ _ _ _ (oddWeight_agrees _), F_weighted _ _ _ _ (oddWeight_agrees _)]


theorem ell_pair (s : SpinIndex) (c : PackedCoordinates) : ellP (packedBilinear (s, (1 : Fin 3)) (s, (2 : Fin 3)) c) = -phase (spinPairEquiv s).1 * ellP c := by
  obtain ⟨⟨j, ρ⟩, rfl⟩ := spinPairEquiv.symm.surjective s
  have hz : ∀ i : Fin 24, i ∉ (∅ : Finset (Fin 24)) := fun i => Finset.notMem_empty i
  rw [Equiv.apply_symm_apply, ellP_apply, ellP_apply]
  have hr : ρ = 0 ∨ ρ = 1 := by have := ρ.isLt; rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | h
                                · exact Or.inl (Fin.ext (by simpa using h))
                                · exact Or.inr (Fin.ext h)
  rcases hr with rfl | rfl
  · rw [F_even]; exact turned (pair_even j) (F c) 8 j.isLt le_rfl ∅ (hz _) (hz _)
  · rw [F_odd]; exact turned (pair_odd j) (F c) 8 j.isLt le_rfl ∅ (hz _) (hz _)

/-- The sign of `γ⁸` and the phase cancel on every one of the sixteen pairs. -/
theorem sign_phase (s : SpinIndex) : (axisEightSign s.val : ℂ) * -phase (spinPairEquiv s).1 = Complex.I := by
  have h : ((spinPairEquiv s).1).val = s.val / 2 := by
    obtain ⟨⟨j, ρ⟩, rfl⟩ := spinPairEquiv.symm.surjective s
    rw [Equiv.apply_symm_apply, FCP.SeedWitness.spin_val]; have := ρ.isLt; change j.val = _; omega
  unfold axisEightSign phase
  rw [h]
  by_cases hs : s.val < 8
  · rw [ite_eq_left hs, ite_eq_right (by omega)]; push_cast; ring
  · rw [ite_eq_right hs, ite_eq_left (by omega)]; push_cast; ring

theorem ell_axis (c : PackedCoordinates) : ellP (packedAxisEight c) = 16 * Complex.I * ellP c := by
  unfold packedAxisEight packedContraction
  rw [map_sum]
  have h : ∀ s ∈ (Finset.univ : Finset SpinIndex), ellP ((axisEightSign s.val : ℂ) • packedBilinear (s, (1 : Fin 3)) (s, (2 : Fin 3)) c) = Complex.I * ellP c := fun s _ => by
    rw [map_smul, smul_eq_mul, ell_pair, ← mul_assoc, sign_phase]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-! ### Transport, for any spaces. -/
section Generic
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem real_smul (ℓ : V →ₗ[ℂ] ℂ) (a : ℝ) (v : V) : ℓ (a • v) = (a : ℂ) * ℓ v := by rw [← Complex.coe_smul, map_smul, smul_eq_mul]

theorem left_poly (ℓ : V →ₗ[ℂ] ℂ) {T : V →L[ℝ] V} {e : ℝ} (h : ∀ v, ℓ (T v) = (e : ℂ) * ℓ v) (q : ℝ[X]) (v : V) : ℓ (aeval T q v) = ((q.eval e : ℝ) : ℂ) * ℓ v := by
  have hp : ∀ n : ℕ, ∀ v, ℓ ((T ^ n) v) = ((e ^ n : ℝ) : ℂ) * ℓ v := fun n => by
    induction n with
    | zero => intro v; rw [pow_zero, pow_zero, Complex.ofReal_one, one_mul]; rfl
    | succ n ih => intro v; rw [pow_succ', mul_apply_eq_comp, h, ih, pow_succ]; push_cast; ring
  rw [aeval_eq_sum_range, _root_.sum_apply, map_sum, eval_eq_sum_range, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [_root_.smul_apply, real_smul, hp, Complex.ofReal_mul, mul_assoc]
end Generic

/-- **The functional on the fermion space.** -/
def ell : Fermion 2 →ₗ[ℂ] ℂ := ellP.comp packedCarrier.symm.toLinearEquiv.toLinearMap

theorem ell_carrier (c : PackedCoordinates) : ell (packedCarrier c) = ellP c := congrArg ellP (packedCarrier.symm_apply_apply c)

/-- The lowest level at unit rank one, `- 8 √2`. -/
def e₀ : ℝ := -(16 * (1 / Real.sqrt 2))

theorem field_anchor (v : Fermion 2) : FieldPowers.Y anchorRay v = (1 / Real.sqrt 2 : ℝ) • originalTrialK pairedAlgebraData 0 8 v := by
  rw [FieldPowers.field_eq, coreY_anchorRay]

theorem K_carrier (c : PackedCoordinates) : originalTrialK pairedAlgebraData 0 8 (packedCarrier c) = Complex.I • packedCarrier (packedAxisEight c) := packedAxisEight_original c

theorem ell_K (c : PackedCoordinates) : ell (originalTrialK pairedAlgebraData 0 8 (packedCarrier c)) = Complex.I * (16 * Complex.I * ellP c) := by
  rw [K_carrier, map_smul, ell_carrier, ell_axis, smul_eq_mul]

/-- **`ell` is a left eigenfunctional of the original field**, for the lowest level. -/
theorem ell_field (v : Fermion 2) : ell (FieldPowers.Y anchorRay v) = (e₀ : ℂ) * ell v := by
  obtain ⟨c, rfl⟩ := packedCarrier.surjective v
  rw [field_anchor, real_smul, ell_K, ell_carrier]
  unfold e₀
  rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination (16 * ((1 / Real.sqrt 2 : ℝ) : ℂ) * ellP c) * Complex.I_sq

theorem ell_poly (q : ℝ[X]) (v : Fermion 2) : ell (aeval (FieldPowers.Y anchorRay) q v) = ((q.eval e₀ : ℝ) : ℂ) * ell v := left_poly ell ell_field q v

theorem ell_packedSeed : ellP literalPackedSeed = 896 := by
  have h := L_tree (s := seedCoefficient) (c := F literalPackedSeed) (fun n hn => maskReindex_at literalPackedSeed ⟨n, hn⟩) 8 le_rfl 0 (dvd_zero _) (by norm_num)
  have h0 : decodeNat 24 0 = ∅ := by ext k; simp [mem_decodeNat]
  rw [h0, FCP.SeedSum.tree_value] at h
  rw [ellP_apply, h]
  simp [toC]

/-- The value on the original invariant fermion vector. -/
theorem ell_seed : ell FCP.BFSSFixed52Independent.originalFixed52Seed = 896 / (Real.sqrt 8072064 : ℂ) := by
  unfold FCP.BFSSFixed52Independent.originalFixed52Seed
  rw [real_smul, ell_carrier, ell_packedSeed]; push_cast; ring

/-- **The channel exists.** -/
theorem channel (q : ℝ[X]) (hq : q.eval e₀ ≠ 0) : FieldPowers.Z q anchorRay ≠ 0 := by
  intro h
  have h1 := ell_poly q FCP.BFSSFixed52Independent.originalFixed52Seed
  change ell (FieldPowers.Z q anchorRay) = _ at h1
  rw [h, map_zero, ell_seed] at h1
  have h2 : (Real.sqrt 8072064 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hq) (div_ne_zero (by norm_num) h2) h1.symm

#print axioms ell_field
#print axioms ell_seed
#print axioms channel
end
end FCP.Channel
