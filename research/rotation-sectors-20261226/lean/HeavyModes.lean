import FrozenGap
import LowestLevel

/-! LOCAL CANDIDATE, not qualified. The link between `FrozenGap` and `LowestLevel`.

Heavy fermions `a_α`, `b_α` on a complex Hilbert space, self-adjoint with square one, coupled by `κ i Σ g_α a_α b_α`, `κ = ±1`, `g_α = (γ_8)_{αα}`. The occupation numbers `n_α = (1 - κ g_α i a_α b_α)/2` are commuting projections. The state with no mode occupied satisfies the hypothesis of `LowestLevel.half_turn` with `z = -κ i`. -/
set_option autoImplicit false

namespace FCP.HeavyModes
noncomputable section
open FCP.FrozenGap FCP.LowestLevel
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
attribute [local instance] InnerProductSpace.complexToReal

/-- `κ g_α i`. -/
def s (κ : ℤ) (α : Fin 16) : ℂ := (κ : ℂ) * (g8 α : ℤ) * Complex.I

/-- Occupation number of the mode `α`. -/
def n (κ : ℤ) (a b : Fin 16 → F →L[ℂ] F) (α : Fin 16) : F →L[ℝ] F := ((1 / 2 : ℂ) • (1 - s κ α • (a α * b α))).restrictScalars ℝ

theorem n_apply (κ : ℤ) (a b : Fin 16 → F →L[ℂ] F) (α : Fin 16) (y : F) : n κ a b α y = (1 / 2 : ℂ) • (y - s κ α • a α (b α y)) := rfl

theorem g8_sq (α : Fin 16) : g8 α * g8 α = 1 := by revert α; decide

theorem s_sq {κ : ℤ} (hκ : κ * κ = 1) (α : Fin 16) : s κ α * s κ α = -1 := by
  have h1 : (κ : ℂ) * κ = 1 := by exact_mod_cast hκ
  have h2 : ((g8 α : ℤ) : ℂ) * (g8 α : ℤ) = 1 := by exact_mod_cast g8_sq α
  unfold s
  linear_combination ((κ : ℂ) * κ * ((g8 α : ℤ) : ℂ) * (g8 α : ℤ)) * Complex.I_mul_I - ((g8 α : ℤ) : ℂ) * (g8 α : ℤ) * h1 - h2

theorem s_conj (κ : ℤ) (α : Fin 16) : starRingEnd ℂ (s κ α) = -s κ α := by
  unfold s; rw [map_mul, map_mul, Complex.conj_I, map_intCast, map_intCast, mul_neg]

variable {κ : ℤ} (hκ : κ * κ = 1) {a b : Fin 16 → F →L[ℂ] F} (sa : ∀ α y, a α (a α y) = y) (sb : ∀ α y, b α (b α y) = y) (ca : ∀ α β, α ≠ β → ∀ y, a α (a β y) = -a β (a α y)) (cb : ∀ α β, α ≠ β → ∀ y, b α (b β y) = -b β (b α y))
  (cab : ∀ α β y, a α (b β y) = -b β (a α y)) (ha : ∀ α x y, inner ℂ (a α x) y = inner ℂ x (a α y)) (hb : ∀ α x y, inner ℂ (b α x) y = inner ℂ x (b α y))

include hκ sa sb cab in
theorem idem (α : Fin 16) (y : F) : n κ a b α (n κ a b α y) = n κ a b α y := by
  have h1 : a α (b α (a α (b α y))) = -y := by
    have e : b α (a α (b α y)) = -a α y := by rw [show b α (a α (b α y)) = -a α (b α (b α y)) by rw [cab α α (b α y), neg_neg], sb]
    rw [e, map_neg, sa]
  have h2 : a α (b α ((1 / 2 : ℂ) • (y - s κ α • a α (b α y)))) = (1 / 2 : ℂ) • (a α (b α y) + s κ α • y) := by
    rw [map_smul, map_smul, map_sub, map_sub, map_smul, map_smul, h1, smul_neg, sub_neg_eq_add]
  rw [n_apply, n_apply, h2]
  have h3 : ∀ v : F, (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (y - s κ α • v) - s κ α • (1 / 2 : ℂ) • (v + s κ α • y)) = (1 / 2 : ℂ) • (((1 - s κ α * s κ α) / 2) • y - s κ α • v) := fun v => by module
  rw [h3, s_sq hκ]
  norm_num

include ha hb cab in
theorem symm (α : Fin 16) (x y : F) : inner ℝ (n κ a b α x) y = inner ℝ x (n κ a b α y) := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  congr 1
  rw [n_apply, n_apply, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, ha, hb, s_conj]
  have h1 : b α (a α y) = -a α (b α y) := by rw [cab, neg_neg]
  rw [h1, inner_neg_right]
  have h2 : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, Complex.conj_ofNat]
  rw [h2]; ring

include ca cb cab in
theorem comm (α β : Fin 16) (y : F) : n κ a b α (n κ a b β y) = n κ a b β (n κ a b α y) := by
  by_cases h : α = β
  · rw [h]
  have h1 : a α (b α (a β (b β y))) = a β (b β (a α (b α y))) := by
    have e1 : ∀ z, b α (a β z) = -a β (b α z) := fun z => by rw [cab, neg_neg]
    have e2 : ∀ z, b β (a α z) = -a α (b β z) := fun z => by rw [cab, neg_neg]
    rw [e1, e2, map_neg, map_neg, ca α β h, cb α β h, map_neg, map_neg, neg_neg]
  simp only [n_apply, map_smul, map_sub, h1]
  module

include hκ sa in
/-- **No mode occupied** is the lowest level of `LowestLevel`. -/
theorem vacuum {α : Fin 16} {y : F} (h : n κ a b α y = 0) : b α y = (-(κ : ℂ) * Complex.I * (g8 α : ℤ)) • a α y := by
  rw [n_apply, smul_eq_zero_iff_right (by norm_num), sub_eq_zero] at h
  have h1 : a α y = s κ α • b α y := by
    conv_lhs => rw [h]
    rw [map_smul, sa]
  have h2 : b α y = (-s κ α) • a α y := by rw [h1, smul_smul, neg_mul, s_sq hκ, neg_neg, one_smul]
  rw [h2]; congr 1; unfold s; ring

include hκ sa sb ca cb cab in
/-- The projection on the lowest level of all 16 modes maps into it. -/
theorem lowest (y : F) (α : Fin 16) : b α (empty (n κ a b) (List.finRange 16) y) = (-(κ : ℂ) * Complex.I * (g8 α : ℤ)) • a α (empty (n κ a b) (List.finRange 16) y) :=
  vacuum hκ sa (kills (idem hκ sa sb cab) (comm ca cb cab) _ (List.mem_finRange α) y)

#print axioms idem
#print axioms symm
#print axioms comm
#print axioms lowest
end
end FCP.HeavyModes
