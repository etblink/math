import OddStatements

/-! SUPPLEMENT to ODS1, answers to an outside reading. Not part of the gate, not qualified.

`negative`: for `ℓ < 0` the space `S ℓ` is zero, so T2 to T5 and T7 say nothing there.
The link between the operators `J i 8` of T2 and the rotations of T3 is in `TurnDerivative`. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.OddBridge
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.OddTarget FCP.OddLevel FCP.WeightRestriction FCP.HeavySplit FCP.TypeStates
local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

section Algebra
variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : Fin 9 → Fin 9 → Module.End ℂ V} {e : V →ₗ[ℂ] E}

/-- A nonzero highest-weight vector has `ℓ ≥ 0`: `‖(J_80 - i J_70) v‖² = 2 ℓ ‖v‖²`. -/
theorem weight_nonneg (hJ : Rotations J) (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g))) (he : Function.Injective e) {ℓ : ℝ} {v : V} (hv : HW J (ℓ : ℂ) v) (h0 : v ≠ 0) : 0 ≤ ℓ := by
  obtain ⟨h1, h2, -⟩ := hv
  have h3 := h2 0 (by decide) (by decide)
  have hc : J 8 0 (J 7 0 v) - J 7 0 (J 8 0 v) = Complex.I • J 8 7 v := by
    have h := congrArg (fun T : Module.End ℂ V => T v) (hJ.comm 8 0 7 0)
    simp only [Fin.isValue, show ¬(0 : Fin 9) = 7 by decide, show ¬(8 : Fin 9) = 7 by decide, show ¬(8 : Fin 9) = 0 by decide, ite_false, ite_true, sub_zero, zero_sub, add_zero] at h
    have h' : J 8 0 (J 7 0 v) - J 7 0 (J 8 0 v) = (-Complex.I) • -(J 8 7 v) := h
    rw [h', smul_neg, neg_smul, neg_neg]
  have h4 : (inner ℂ (e (J 7 0 v)) (e (J 7 0 v)) : ℂ) = ((ℓ / 2 : ℝ) : ℂ) * inner ℂ (e v) (e v) := by
    have a1 : (inner ℂ (e v) (e (J 8 0 (J 7 0 v))) : ℂ) = Complex.I * inner ℂ (e (J 7 0 v)) (e (J 7 0 v)) := by
      rw [← hs, h3, map_smul, inner_smul_left]; simp
    have a2 : (inner ℂ (e v) (e (J 7 0 (J 8 0 v))) : ℂ) = -Complex.I * inner ℂ (e (J 7 0 v)) (e (J 7 0 v)) := by
      rw [← hs, h3, map_smul, inner_smul_right]
    have a3 := congrArg (fun w => (inner ℂ (e v) (e w) : ℂ)) hc
    simp only [map_sub, map_smul, inner_sub_right, inner_smul_right, h1] at a3
    rw [a1, a2] at a3
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have a4 : Complex.I * (2 * inner ℂ (e (J 7 0 v)) (e (J 7 0 v)) - (ℓ : ℂ) * inner ℂ (e v) (e v)) = 0 := by linear_combination a3
    have a5 := (mul_eq_zero.mp a4).resolve_left hI
    push_cast; linear_combination a5 / 2
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h4
  have h5 : ‖e (J 7 0 v)‖ ^ 2 = ℓ / 2 * ‖e v‖ ^ 2 := Complex.ofReal_injective (by push_cast; push_cast at h4; exact h4)
  have h6 : 0 < ‖e v‖ ^ 2 := by
    have : e v ≠ 0 := fun h => h0 (he (by rw [h, map_zero]))
    positivity
  by_contra h7
  nlinarith [sq_nonneg ‖e (J 7 0 v)‖]
end Algebra

/-- **For `ℓ < 0` there are no functions of the type.** -/
theorem phys_negative (ℓ : {ℓ : ℤ // Odd ℓ}) (hn : (ℓ : ℤ) < 0) : phys ℓ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro f ⟨⟨W, -, h2, h3, h4⟩, -⟩
  by_contra h0
  obtain ⟨v, -, h6, _, h7⟩ := h3 W le_rfl h2 fun h => h0 (by rw [h, Submodule.mem_bot] at h4; exact h4)
  have h8 := (single_iff _ ℓ v).mp h7
  rw [show (((ℓ : ℤ)) : ℂ) = ((((ℓ : ℤ) : ℝ)) : ℂ) by push_cast; rfl] at h8
  have h9 := weight_nonneg (FCP.FrameField.rot_rotations M) rot_symmetric coreToL2_injective h8 h6
  have : (0 : ℤ) ≤ ℓ := by exact_mod_cast h9
  omega

theorem negative (ℓ : {ℓ : ℤ // Odd ℓ}) (hn : (ℓ : ℤ) < 0) : S ℓ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  rw [mem_S, phys_negative ℓ hn, Submodule.map_bot, Submodule.bot_coe, closure_singleton] at hu
  exact Subtype.ext hu

#print axioms weight_nonneg
#print axioms negative
end
end FCP.OddBridge
