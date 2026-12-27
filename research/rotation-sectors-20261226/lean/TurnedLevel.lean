import LevelSymmetry

/-! LOCAL CANDIDATE, not qualified. Obligation D1c of `PROOF_OBLIGATION_ODD`, completed: the two heavy colours may be turned into each other.

On the slice `x_{·c} = r e_8` the combined half-turn about a heavy colour axis changes the sign of one of the two coordinates `s` along the frozen direction. It fixes a given `s` only if the axis is chosen perpendicular to `s`. The lowest level does not depend on that choice. -/
set_option autoImplicit false

namespace FCP.TurnedLevel
noncomputable section
open FCP.LightInvariants FCP.LowestLevel FCP.LevelSymmetry FCP.HeavyModes FCP.FrozenGap
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
attribute [local instance] InnerProductSpace.complexToReal

/-- The heavy families in turned colour axes. -/
def ta (u v : ℝ) (a b : Fin 16 → F →L[ℂ] F) (α : Fin 16) : F →L[ℂ] F := (u : ℂ) • a α + (v : ℂ) • b α
def tb (u v : ℝ) (a b : Fin 16 → F →L[ℂ] F) (α : Fin 16) : F →L[ℂ] F := (u : ℂ) • b α - (v : ℂ) • a α

variable {κ : ℤ} {a b c : Fin 16 → F →L[ℂ] F} (sa : ∀ α y, a α (a α y) = y) (sb : ∀ α y, b α (b α y) = y) (cab : ∀ α β y, a α (b β y) = -b β (a α y)) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1)

theorem ta_apply (α : Fin 16) (y : F) : ta u v a b α y = (u : ℂ) • a α y + (v : ℂ) • b α y := rfl
theorem tb_apply (α : Fin 16) (y : F) : tb u v a b α y = (u : ℂ) • b α y - (v : ℂ) • a α y := rfl

include huv in
theorem unit : (u : ℂ) * u + (v : ℂ) * v = 1 := by rw [← pow_two, ← pow_two]; exact_mod_cast huv

include sa sb cab huv in
/-- The occupation numbers do not see the turn. -/
theorem number_turn : n κ (ta u v a b) (tb u v a b) = n κ a b := by
  funext α; ext1 y
  have h1 : ta u v a b α (tb u v a b α y) = a α (b α y) := by
    have h2 : b α (a α y) = -a α (b α y) := by rw [cab, neg_neg]
    rw [ta_apply, tb_apply]
    simp only [map_sub, map_smul, sa, sb, h2]
    have h3 := congrArg (fun z : ℂ => z • a α (b α y)) (unit huv)
    simp only [one_smul, add_smul] at h3
    refine Eq.trans ?_ h3; module
  rw [n_apply, n_apply, h1]

include huv in
/-- The generators do not see the turn either. -/
theorem generator_turn (i j : Fin 9) : biv (lin (ta u v a b)) i j + biv (lin (tb u v a b)) i j = biv (lin a) i j + biv (lin b) i j := by
  simp only [biv, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => congrArg _ (LinearMap.ext fun y => ?_)
  change ta u v a b α (ta u v a b β y) + tb u v a b α (tb u v a b β y) = a α (a β y) + b α (b β y)
  simp only [ta_apply, tb_apply, map_add, map_sub, map_smul]
  have h3 := congrArg (fun z : ℂ => z • (a α (a β y) + b α (b β y))) (unit huv)
  simp only [one_smul, add_smul] at h3
  refine Eq.trans ?_ h3; module

section Relations
include sa sb cab huv in
theorem ta_sq (α : Fin 16) (y : F) : ta u v a b α (ta u v a b α y) = y := by
  have h2 : b α (a α y) = -a α (b α y) := by rw [cab, neg_neg]
  simp only [ta_apply, map_add, map_smul, sa, sb, h2]
  have h3 := congrArg (fun z : ℂ => z • y) (unit huv)
  simp only [one_smul, add_smul] at h3
  refine Eq.trans ?_ h3; module

include sa sb cab huv in
theorem tb_sq (α : Fin 16) (y : F) : tb u v a b α (tb u v a b α y) = y := by
  have h2 : b α (a α y) = -a α (b α y) := by rw [cab, neg_neg]
  simp only [tb_apply, map_sub, map_smul, sa, sb, h2]
  have h3 := congrArg (fun z : ℂ => z • y) (unit huv)
  simp only [one_smul, add_smul] at h3
  refine Eq.trans ?_ h3; module

variable (ca : ∀ α β, α ≠ β → ∀ y, a α (a β y) = -a β (a α y)) (cb : ∀ α β, α ≠ β → ∀ y, b α (b β y) = -b β (b α y))
include ca cb cab
theorem ta_anti (α β : Fin 16) (h : α ≠ β) (y : F) : ta u v a b α (ta u v a b β y) = -ta u v a b β (ta u v a b α y) := by
  simp only [ta_apply, map_add, map_smul, ca α β h, cb α β h, cab]; module

theorem tb_anti (α β : Fin 16) (h : α ≠ β) (y : F) : tb u v a b α (tb u v a b β y) = -tb u v a b β (tb u v a b α y) := by
  simp only [tb_apply, map_sub, map_smul, ca α β h, cb α β h, cab]; module

include sa sb
theorem tab_anti (α β : Fin 16) (y : F) : ta u v a b α (tb u v a b β y) = -tb u v a b β (ta u v a b α y) := by
  by_cases h : α = β
  · subst h; simp only [ta_apply, tb_apply, map_add, map_sub, map_smul, sa, sb, cab]; module
  · simp only [ta_apply, tb_apply, map_add, map_sub, map_smul, ca α β h, cb α β h, cab]; module
end Relations

/-- **The component of odd type vanishes, half-turn about any heavy colour axis.** -/
theorem odd_component_turned [FiniteDimensional ℂ F] (hκ : κ * κ = 1) (sa : ∀ α y, a α (a α y) = y) (sb : ∀ α y, b α (b α y) = y) (sc : ∀ α y, c α (c α y) = y)
    (ca : ∀ α β, α ≠ β → ∀ y, a α (a β y) = -a β (a α y)) (cb : ∀ α β, α ≠ β → ∀ y, b α (b β y) = -b β (b α y)) (cc : ∀ α β, α ≠ β → ∀ y, c α (c β y) = -c β (c α y))
    (cab : ∀ α β y, a α (b β y) = -b β (a α y)) (cac : ∀ α β y, a α (c β y) = -c β (a α y)) (cbc : ∀ α β y, b α (c β y) = -c β (b α y))
    (ha : ∀ α x y, inner ℂ (a α x) y = inner ℂ x (a α y)) (hb : ∀ α x y, inner ℂ (b α x) y = inner ℂ x (b α y)) (huv : u ^ 2 + v ^ 2 = 1) {y : F}
    (h : ∀ i j : Fin 9, (i, j) ∈ [((0 : Fin 9), (1 : Fin 9)), (5, 6), (2, 4), (1, 3), (4, 6)] → (biv (lin a) i j + biv (lin b) i j + biv (lin c) i j) y = 0)
    (hodd : (rot (lin (ta u v a b)) * rot (lin (tb u v a b)) * rot (lin c) * half (lin (tb u v a b)) (lin c)) y = -((4096 : ℂ) • y)) : empty (n κ a b) (List.finRange 16) y = 0 := by
  rw [← number_turn sa sb cab huv]
  refine odd_component hκ (ta_sq sa sb cab huv) (tb_sq sa sb cab huv) (ta_anti cab ca cb) (tb_anti cab ca cb) (tab_anti sa sb cab ca cb) (fun α x y => ?_) (fun α x y => ?_) sc cc (fun α β y => ?_) (fun α β y => ?_) (fun i j hij => ?_) hodd
  · simp only [ta_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, ha, hb, Complex.conj_ofReal]
  · simp only [tb_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, ha, hb, Complex.conj_ofReal]
  · simp only [ta_apply, map_add, map_smul, cac, cbc]; module
  · simp only [tb_apply, map_sub, map_smul, cac, cbc]; module
  · rw [generator_turn huv]; exact h i j hij

#print axioms number_turn
#print axioms generator_turn
#print axioms odd_component_turned
end
end FCP.TurnedLevel
