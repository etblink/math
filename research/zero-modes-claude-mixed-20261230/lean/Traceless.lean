import VectorExpr

/-! LOCAL CANDIDATE, not qualified. The traceless bilinears `Σ_i (K_{ic}² - K_{id}²)`, `Σ_i {K_{ic}, K_{id}}` vanish on the seed.

By the label permutations, each is zero if `9 a + 72 b = 0` for two inner products `a, b` with labels `8, 7`. The kernel
evaluates them for the three colour pairs and the seven block occupations (`trace_ok`). -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.BlockArrays
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.DigitArrays FCP.ColourSpin FCP.H3Source FCP.RowSwap FCP.LiteralGenerators FCP.TensorTree FCP.SeedTensor
open FCP.TriangleGauge (sp)
open Finset
open scoped InnerProductSpace

/-- Inner product of two expressions, evaluated. -/
noncomputable def dt (F : ℕ → ℕ) (k n : ℕ) (e e' : Ex) : ℤ := dott k n (vl F k e) (rvv k (vl F k e'))
theorem dt_eq {f : ℕ → ℕ → ℕ → ℤ} {F : ℕ → ℕ} {k n : ℕ} (hk : k < 7) (hn : n ≤ 46) (hF : ∀ i, St k n (f i k) (F i)) {e e' : Ex} (h : ok F k n e = true) (h' : ok F k n e' = true) :
    dsum k (sem f e k) (sem f e' k) = dt F k n e e' := by
  have hb : n < B := hn.trans_lt (by decide)
  exact st_dot hk hn (ex_rep hk hb hF e h) (ex_rep hk hb hF e' h')

/-- The values. -/
def jQ : ℕ → ℤ := fun k => [0, 7112448, 959949312, 1877847552, 959949312, 7112448, 0].getD k 0
def jR : ℕ → ℤ := fun k => [0, 4741632, -197492736, -90994176, -197492736, 4741632, 0].getD k 0
def jS (c d : Fin 3) : ℕ → ℤ := fun k => if c.val + d.val = 2 ∧ k % 2 = 0 then -jR k else jR k
/-- The inner products of a colour pair. -/
noncomputable def jD (c d : Fin 3) (k : ℕ) : Bool :=
  (ok (F₀ k) k 30 (ddE c d 0 (.b 0)) && ok (F₀ k) k 30 (ddE c d 1 (.b 0))) &&
    (decide (dt (F₀ k) k 30 (ddE c d 0 (.b 0)) (ddE c d 0 (.b 0)) = jQ k) && decide (dt (F₀ k) k 30 (ddE c d 0 (.b 0)) (ddE c d 1 (.b 0)) = jR k))
noncomputable def jE (c d : Fin 3) (k : ℕ) : Bool :=
  (ok (F₀ k) k 30 (eeE c d 0 (.b 0)) && ok (F₀ k) k 30 (eeE c d 1 (.b 0))) &&
    (decide (dt (F₀ k) k 30 (eeE c d 0 (.b 0)) (eeE c d 0 (.b 0)) = jQ k) && decide (dt (F₀ k) k 30 (eeE c d 0 (.b 0)) (eeE c d 1 (.b 0)) = jS c d k))

theorem d01_3 : jD 0 1 3 = true := by decide +kernel
theorem d02_3 : jD 0 2 3 = true := by decide +kernel
theorem d12_3 : jD 1 2 3 = true := by decide +kernel
theorem e01_3 : jE 0 1 3 = true := by decide +kernel
theorem e02_3 : jE 0 2 3 = true := by decide +kernel
theorem e12_3 : jE 1 2 3 = true := by decide +kernel
theorem d_24 : ((jD 0 1 2 && jD 0 2 2 && jD 1 2 2) && (jD 0 1 4 && jD 0 2 4 && jD 1 2 4)) = true := by decide +kernel
theorem e_24 : ((jE 0 1 2 && jE 0 2 2 && jE 1 2 2) && (jE 0 1 4 && jE 0 2 4 && jE 1 2 4)) = true := by decide +kernel
theorem d_out : ∀ k < 7, k ≠ 2 → k ≠ 3 → k ≠ 4 → (jD 0 1 k && jD 0 2 k && jD 1 2 k) = true := by decide +kernel
theorem e_out : ∀ k < 7, k ≠ 2 → k ≠ 3 → k ≠ 4 → (jE 0 1 k && jE 0 2 k && jE 1 2 k) = true := by decide +kernel

theorem lt_cases : ∀ c d : Fin 3, c < d → (c = 0 ∧ d = 1) ∨ (c = 0 ∧ d = 2) ∨ (c = 1 ∧ d = 2) := by decide
theorem jD_all {c d : Fin 3} (h : c < d) {k : ℕ} (hk : k < 7) : jD c d k = true := by
  have a := d_24
  simp only [Bool.and_eq_true] at a
  by_cases h2 : k = 2
  · subst h2; rcases lt_cases c d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [a.1.1.1, a.1.1.2, a.1.2]
  by_cases h3 : k = 3
  · subst h3; rcases lt_cases c d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [d01_3, d02_3, d12_3]
  by_cases h4 : k = 4
  · subst h4; rcases lt_cases c d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [a.2.1.1, a.2.1.2, a.2.2]
  have b := d_out k hk h2 h3 h4
  simp only [Bool.and_eq_true] at b
  rcases lt_cases c d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [b.1.1, b.1.2, b.2]
theorem jE_all {c d : Fin 3} (h : c < d) {k : ℕ} (hk : k < 7) : jE c d k = true := by
  have a := e_24
  simp only [Bool.and_eq_true] at a
  by_cases h2 : k = 2
  · subst h2; rcases lt_cases c d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [a.1.1.1, a.1.1.2, a.1.2]
  by_cases h3 : k = 3
  · subst h3; rcases lt_cases c d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [e01_3, e02_3, e12_3]
  by_cases h4 : k = 4
  · subst h4; rcases lt_cases c d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [a.2.1.1, a.2.1.2, a.2.2]
  have b := e_out k hk h2 h3 h4
  simp only [Bool.and_eq_true] at b
  rcases lt_cases c d h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [b.1.1, b.1.2, b.2]

theorem jD_val {c d : Fin 3} (h : c < d) {k : ℕ} (hk : k < 7) : dsum k (sem f₀ (ddE c d 0 (.b 0)) k) (sem f₀ (ddE c d 0 (.b 0)) k) = jQ k ∧ dsum k (sem f₀ (ddE c d 0 (.b 0)) k) (sem f₀ (ddE c d 1 (.b 0)) k) = jR k := by
  have a := jD_all h hk
  unfold jD at a; simp only [Bool.and_eq_true, decide_eq_true_eq] at a
  exact ⟨(dt_eq hk (by decide) (st₀ hk (by decide)) a.1.1 a.1.1).trans a.2.1, (dt_eq hk (by decide) (st₀ hk (by decide)) a.1.1 a.1.2).trans a.2.2⟩
theorem jE_val {c d : Fin 3} (h : c < d) {k : ℕ} (hk : k < 7) : dsum k (sem f₀ (eeE c d 0 (.b 0)) k) (sem f₀ (eeE c d 0 (.b 0)) k) = jQ k ∧ dsum k (sem f₀ (eeE c d 0 (.b 0)) k) (sem f₀ (eeE c d 1 (.b 0)) k) = jS c d k := by
  have a := jE_all h hk
  unfold jE at a; simp only [Bool.and_eq_true, decide_eq_true_eq] at a
  exact ⟨(dt_eq hk (by decide) (st₀ hk (by decide)) a.1.1 a.1.1).trans a.2.1, (dt_eq hk (by decide) (st₀ hk (by decide)) a.1.1 a.1.2).trans a.2.2⟩

/-- Relative unit of the anticommutators at the labels `8` and `7`. -/
def jT (c d : Fin 3) (k : ℕ) : ℤ := (cj (z2 c d 0 k) (z2 c d 1 k)).1 / 16
theorem unit_ee : ∀ c d : Fin 3, ∀ k < 7, cj (z2 c d 0 k) (z2 c d 0 k) = (16 * 1, 0) ∧ cj (z2 c d 0 k) (z2 c d 1 k) = (16 * jT c d k, 0) := by decide
theorem sum_ee : ∀ c d : Fin 3, c < d → 9 * (16 * ∑ k ∈ range 7, 1 * jQ k) + 72 * (16 * ∑ k ∈ range 7, jT c d k * jS c d k) = 0 := by decide

noncomputable section
theorem gv_val {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] {B : ℕ → ℕ → A} (hB : ∀ k < 7, ∀ k' < 7, ∀ i < DD (nn k), ∀ j < DD (nn k'), ⟪B k i, B k' j⟫_ℂ = if k = k' ∧ i = j then 1 else 0) (f : ℕ → ℕ → ℕ → ℤ) (z z' : ℕ → ℤ × ℤ)
    (s : ℕ → ℤ) (m : ℤ) (hz : ∀ k < 7, cj (z k) (z' k) = (m * s k, 0)) (e e' : Ex) (val : ℕ → ℤ) (hv : ∀ k < 7, dsum k (sem f e k) (sem f e' k) = val k) :
    ⟪gv B f z e, gv B f z' e'⟫_ℂ = ((m * ∑ k ∈ range 7, s k * val k : ℤ) : ℂ) := by
  rw [gv_inner hB f z z' s m hz, sum_congr rfl fun k hk => by rw [hv k (mem_range.mp hk)]]

section Gen
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {T : Idx → V →L[ℂ] V} {K : Fin 3 → Fin 3 → V →L[ℂ] V} {B : ℕ → ℕ → V}
variable (h : Arr K B) (hK : ∀ a x u, Kv T (sp x, a) u = K a x u)
  (hB : ∀ k < 7, ∀ k' < 7, ∀ i < DD (nn k), ∀ j < DD (nn k'), ⟪B k i, B k' j⟫_ℂ = if k = k' ∧ i = j then 1 else 0)
include h hK hB

theorem dd_gen (hF : Full T (gv B f₀ z1 (.b 0))) {c d : Fin 3} (hcd : c < d) : ∑ i, dd T c d i (gv B f₀ z1 (.b 0)) = 0 := by
  refine dd_zero hF c d ?_
  have a (y : Fin 3) := dd_vec h hK f₀ (.b 0) c d y
  have a0 := a 0; have a1 := a 1
  change dd T c d 8 _ = _ at a0; change dd T c d 7 _ = _ at a1
  rw [a0, a1, gv_val hB f₀ _ _ (fun _ => 1) 16 (fun _ _ => by decide) _ _ jQ fun k hk => (jD_val hcd hk).1, gv_val hB f₀ _ _ (fun _ => 1) 16 (fun _ _ => by decide) _ _ jR fun k hk => (jD_val hcd hk).2]
  have : 9 * (16 * ∑ k ∈ range 7, 1 * jQ k) + 72 * (16 * ∑ k ∈ range 7, 1 * jR k) = 0 := by decide
  exact_mod_cast this
theorem ee_gen (hF : Full T (gv B f₀ z1 (.b 0))) {c d : Fin 3} (hcd : c < d) : ∑ i, ee T c d i (gv B f₀ z1 (.b 0)) = 0 := by
  refine ee_zero hF c d ?_
  have a (y : Fin 3) := ee_vec h hK f₀ (.b 0) c d y
  have a0 := a 0; have a1 := a 1
  change ee T c d 8 _ = _ at a0; change ee T c d 7 _ = _ at a1
  rw [a0, a1, gv_val hB f₀ _ _ (fun _ => 1) 16 (fun k hk => (unit_ee c d k hk).1) _ _ jQ fun k hk => (jE_val hcd hk).1, gv_val hB f₀ _ _ (jT c d) 16 (fun k hk => (unit_ee c d k hk).2) _ _ (jS c d) fun k hk => (jE_val hcd hk).2]
  exact_mod_cast sum_ee c d hcd

omit h hK hB in
theorem dd_swap (c d : Fin 3) (i : Fin 9) (w : V) : dd T d c i w = -dd T c d i w := by unfold dd; abel
omit h hK hB in
theorem ee_swap (c d : Fin 3) (i : Fin 9) (w : V) : ee T d c i w = ee T c d i w := by unfold ee; abel
/-- **The traceless bilinears vanish**, all colour pairs. -/
theorem dd_all (hF : Full T (gv B f₀ z1 (.b 0))) (c d : Fin 3) (hcd : c ≠ d) : ∑ i, dd T c d i (gv B f₀ z1 (.b 0)) = 0 := by
  rcases lt_or_gt_of_ne hcd with l | l
  · exact dd_gen h hK hB hF l
  · simp only [dd_swap d c]; rw [sum_neg_distrib, dd_gen h hK hB hF l, neg_zero]
theorem ee_all (hF : Full T (gv B f₀ z1 (.b 0))) (c d : Fin 3) (hcd : c ≠ d) : ∑ i, ee T c d i (gv B f₀ z1 (.b 0)) = 0 := by
  rcases lt_or_gt_of_ne hcd with l | l
  · exact ee_gen h hK hB hF l
  · simp only [ee_swap d c]; exact ee_gen h hK hB hF l
end Gen

#print axioms dd_all
#print axioms ee_all
end
end FCP.BlockArrays
