import Mathlib

/-! LOCAL CANDIDATE, not qualified. Diagonal representatives without a singular value decomposition.

`x : Fin 9 × Fin 3 → ℝ`. `rowRot i j t` and `colRot b c t` are the plane rotations of two rows and two
columns. If finitely many continuous functions are invariant under all of them, and `Σ x²` is one of
them, then every `x` has a diagonal `y` with the same values (`diagonal`): on the compact set of points
with the same values, maximize `3 y₀₀ + 2 y₁₁ + y₂₂`. The derivative along every plane rotation is zero
at the maximum, and this forces all other entries to vanish. -/

set_option linter.unusedSectionVars false

namespace FCP.DiagonalForm
noncomputable section
open Finset

abbrev Pt := Fin 9 × Fin 3 → ℝ

def rowRot (i j : Fin 9) (t : ℝ) (x : Pt) : Pt := fun p =>
  if p.1 = i then Real.cos t * x (i, p.2) + Real.sin t * x (j, p.2)
  else if p.1 = j then -Real.sin t * x (i, p.2) + Real.cos t * x (j, p.2) else x p
def colRot (b c : Fin 3) (t : ℝ) (x : Pt) : Pt := fun p =>
  if p.2 = b then Real.cos t * x (p.1, b) + Real.sin t * x (p.1, c)
  else if p.2 = c then -Real.sin t * x (p.1, b) + Real.cos t * x (p.1, c) else x p

/-- The generators. -/
def rowGen (i j : Fin 9) (x : Pt) : Pt := fun p => if p.1 = i then x (j, p.2) else if p.1 = j then -x (i, p.2) else 0
def colGen (b c : Fin 3) (x : Pt) : Pt := fun p => if p.2 = b then x (p.1, c) else if p.2 = c then -x (p.1, b) else 0

theorem rowRot_zero (i j : Fin 9) (x : Pt) : rowRot i j 0 x = x := by
  funext p; unfold rowRot; simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, neg_zero, zero_add]
  split_ifs with h1 h2
  · rw [← h1]
  · rw [← h2]
  · rfl
theorem colRot_zero (b c : Fin 3) (x : Pt) : colRot b c 0 x = x := by
  funext p; unfold colRot; simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, neg_zero, zero_add]
  split_ifs with h1 h2
  · rw [← h1]
  · rw [← h2]
  · rfl

theorem trig (t a b : ℝ) : HasDerivAt (fun t => Real.cos t * a + Real.sin t * b) (-Real.sin t * a + Real.cos t * b) t :=
  ((Real.hasDerivAt_cos t).mul_const a).add ((Real.hasDerivAt_sin t).mul_const b)
theorem trig' (t a b : ℝ) : HasDerivAt (fun t => -Real.sin t * a + Real.cos t * b) (-(Real.cos t * a + Real.sin t * b)) t := by
  have := ((Real.hasDerivAt_sin t).neg.mul_const a).add ((Real.hasDerivAt_cos t).mul_const b)
  convert this using 1; ring

theorem rowRot_deriv {i j : Fin 9} (h : i ≠ j) (x : Pt) (t : ℝ) (p : Fin 9 × Fin 3) :
    HasDerivAt (fun t => rowRot i j t x p) (rowGen i j (rowRot i j t x) p) t := by
  unfold rowGen
  by_cases h1 : p.1 = i
  · have e : (fun t => rowRot i j t x p) = fun t => Real.cos t * x (i, p.2) + Real.sin t * x (j, p.2) := by
      funext t; unfold rowRot; rw [ite_eq_left h1]
    rw [e, ite_eq_left h1]
    have : rowRot i j t x (j, p.2) = -Real.sin t * x (i, p.2) + Real.cos t * x (j, p.2) := by
      unfold rowRot; rw [ite_eq_right (Ne.symm h), ite_eq_left rfl]
    rw [this]; exact trig _ _ _
  · by_cases h2 : p.1 = j
    · have e : (fun t => rowRot i j t x p) = fun t => -Real.sin t * x (i, p.2) + Real.cos t * x (j, p.2) := by
        funext t; unfold rowRot; rw [ite_eq_right h1, ite_eq_left h2]
      rw [e, ite_eq_right h1, ite_eq_left h2]
      have : rowRot i j t x (i, p.2) = Real.cos t * x (i, p.2) + Real.sin t * x (j, p.2) := by
        unfold rowRot; rw [ite_eq_left rfl]
      rw [this]; exact trig' _ _ _
    · have e : (fun t => rowRot i j t x p) = fun _ => x p := by
        funext t; unfold rowRot; rw [ite_eq_right h1, ite_eq_right h2]
      rw [e, ite_eq_right h1, ite_eq_right h2]; exact hasDerivAt_const _ _

theorem colRot_deriv {b c : Fin 3} (h : b ≠ c) (x : Pt) (t : ℝ) (p : Fin 9 × Fin 3) :
    HasDerivAt (fun t => colRot b c t x p) (colGen b c (colRot b c t x) p) t := by
  unfold colGen
  by_cases h1 : p.2 = b
  · have e : (fun t => colRot b c t x p) = fun t => Real.cos t * x (p.1, b) + Real.sin t * x (p.1, c) := by
      funext t; unfold colRot; rw [ite_eq_left h1]
    rw [e, ite_eq_left h1]
    have : colRot b c t x (p.1, c) = -Real.sin t * x (p.1, b) + Real.cos t * x (p.1, c) := by
      unfold colRot; rw [ite_eq_right (Ne.symm h), ite_eq_left rfl]
    rw [this]; exact trig _ _ _
  · by_cases h2 : p.2 = c
    · have e : (fun t => colRot b c t x p) = fun t => -Real.sin t * x (p.1, b) + Real.cos t * x (p.1, c) := by
        funext t; unfold colRot; rw [ite_eq_right h1, ite_eq_left h2]
      rw [e, ite_eq_right h1, ite_eq_left h2]
      have : colRot b c t x (p.1, b) = Real.cos t * x (p.1, b) + Real.sin t * x (p.1, c) := by
        unfold colRot; rw [ite_eq_left rfl]
      rw [this]; exact trig' _ _ _
    · have e : (fun t => colRot b c t x p) = fun _ => x p := by
        funext t; unfold colRot; rw [ite_eq_right h1, ite_eq_right h2]
      rw [e, ite_eq_right h1, ite_eq_right h2]; exact hasDerivAt_const _ _

/-- Invariance under all plane rotations. -/
structure Inv (f : Pt → ℝ) : Prop where
  row : ∀ i j, i ≠ j → ∀ t x, f (rowRot i j t x) = f x
  col : ∀ b c, b ≠ c → ∀ t x, f (colRot b c t x) = f x

/-- The diagonal point. -/
def dg (σ : Fin 3 → ℝ) : Pt := fun p => if p.1.val = p.2.val then σ p.2 else 0

def ss (x : Pt) : ℝ := ∑ p, x p ^ 2

/-- The height. -/
def ht (x : Pt) : ℝ := 3 * x (0, 0) + 2 * x (1, 1) + x (2, 2)

theorem ht_deriv {γ : ℝ → Pt} {γ' : Pt} {t : ℝ} (h : ∀ p, HasDerivAt (fun t => γ t p) (γ' p) t) :
    HasDerivAt (fun t => ht (γ t)) (ht γ') t :=
  (((h (0, 0)).const_mul 3).add ((h (1, 1)).const_mul 2)).add (h (2, 2))

/-- **Diagonal representative.** -/
theorem diagonal {f g : Pt → ℝ} (cf : Continuous f) (cg : Continuous g) (hf : Inv f) (hg : Inv g) (hs : Inv ss) (x : Pt) :
    ∃ σ, f (dg σ) = f x ∧ g (dg σ) = g x ∧ ss (dg σ) = ss x := by
  have cs : Continuous ss := by unfold ss; fun_prop
  let Ω : Set Pt := {y | f y = f x ∧ g y = g x ∧ ss y = ss x}
  have closed : IsClosed Ω :=
    (isClosed_eq cf continuous_const).inter ((isClosed_eq cg continuous_const).inter (isClosed_eq cs continuous_const))
  have bdd : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := Real.sqrt (ss x))).subset fun y hy => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro p
    rw [← hy.2.2, Real.norm_eq_abs]
    exact Real.abs_le_sqrt (single_le_sum (f := fun p => y p ^ 2) (fun q _ => sq_nonneg _) (mem_univ p))
  have cpt : IsCompact Ω := Metric.isCompact_of_isClosed_isBounded closed bdd
  have ch : Continuous ht := by unfold ht; fun_prop
  obtain ⟨y, hy, hm⟩ := cpt.exists_isMaxOn ⟨x, rfl, rfl, rfl⟩ ch.continuousOn
  have hr (i j : Fin 9) (h : i ≠ j) : ht (rowGen i j y) = 0 := by
    have d := ht_deriv (t := 0) (fun p => rowRot_deriv h y 0 p)
    rw [rowRot_zero] at d
    refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) d
    rw [rowRot_zero]
    exact hm ⟨(hf.row i j h t y).trans hy.1, (hg.row i j h t y).trans hy.2.1, (hs.row i j h t y).trans hy.2.2⟩
  have hc (b c : Fin 3) (h : b ≠ c) : ht (colGen b c y) = 0 := by
    have d := ht_deriv (t := 0) (fun p => colRot_deriv h y 0 p)
    rw [colRot_zero] at d
    refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) d
    rw [colRot_zero]
    exact hm ⟨(hf.col b c h t y).trans hy.1, (hg.col b c h t y).trans hy.2.1, (hs.col b c h t y).trans hy.2.2⟩
  have low (k : Fin 9) (hk : 3 ≤ k.val) (a : Fin 3) : y (k, a) = 0 := by
    have k0 : (0 : Fin 9) ≠ k := by intro e; rw [← e] at hk; exact absurd hk (by decide)
    have k1 : (1 : Fin 9) ≠ k := by intro e; rw [← e] at hk; exact absurd hk (by decide)
    have k2 : (2 : Fin 9) ≠ k := by intro e; rw [← e] at hk; exact absurd hk (by decide)
    have r0 := hr 0 k k0
    have r1 := hr 1 k k1
    have r2 := hr 2 k k2
    unfold ht rowGen at r0 r1 r2
    simp [k0, k1, k2] at r0 r1 r2
    fin_cases a
    · exact r0
    · exact r1
    · exact r2
  have off : y (0, 1) = 0 ∧ y (1, 0) = 0 ∧ y (0, 2) = 0 ∧ y (2, 0) = 0 ∧ y (1, 2) = 0 ∧ y (2, 1) = 0 := by
    have a1 := hr 0 1 (by decide)
    have a2 := hr 0 2 (by decide)
    have a3 := hr 1 2 (by decide)
    have b1 := hc 0 1 (by decide)
    have b2 := hc 0 2 (by decide)
    have b3 := hc 1 2 (by decide)
    unfold ht rowGen at a1 a2 a3
    unfold ht colGen at b1 b2 b3
    simp at a1 a2 a3 b1 b2 b3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have e : y = dg fun a => y (Fin.castLE (by decide) a, a) := by
    funext ⟨i, a⟩
    unfold dg
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := off
    by_cases hi : 3 ≤ i.val
    · rw [low i hi a, ite_eq_right (by have := a.isLt; dsimp only; omega)]
    · obtain ⟨i, hi'⟩ := i
      have : i < 3 := by simpa using hi
      interval_cases i <;> fin_cases a <;> first | rfl | assumption
  exact ⟨_, by rw [← e]; exact hy.1, by rw [← e]; exact hy.2.1, by rw [← e]; exact hy.2.2⟩

#print axioms diagonal

end
end FCP.DiagonalForm
