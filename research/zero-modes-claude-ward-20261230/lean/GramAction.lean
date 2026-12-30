import SeedAction
import QuarticForm

/-! LOCAL CANDIDATE, not qualified. Gram forms of the field on a vector killed by the generators.

`θ` are 48 normalized self-adjoint Majorana operators on a complex inner product space, `v` is killed by
all `S_ij`, `C_a`; `H x = Σ x_p K_p`. Infinitesimal invariance gives
* `gram_one`: `⟪K_p v, K_q v⟫ = (160/3)‖v‖² δ_pq`, from the Casimir value `1440` alone;
* `gram_two`: `Σ_e ⟪K_p K_e v, K_q K_e v⟫ = 1288·(160/3)‖v‖² δ_pq`;
* `quart_inv`: `‖H(x)H(x)v‖²` is invariant under every plane rotation of rows and columns. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.GramAction
noncomputable section
open Finset FCP.CarBilinear FCP.ColourSpin FCP.CasimirAlgebra FCP.SeedAction FCP.DiagonalForm FCP.QuarticForm FCP.ReducedTrial
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Symmetric operators. -/
def Sym (T : Module.End ℂ V) : Prop := ∀ a b, ⟪T a, b⟫_ℂ = ⟪a, T b⟫_ℂ

theorem X_sym {θ : Idx → Module.End ℂ V} (sa : ∀ x, Sym (θ x)) {M : Matrix Idx Idx ℂ} (hM : M.transpose = -M)
    (hr : ∀ x y, (starRingEnd ℂ) (M x y) = M x y) : Sym (X θ M) := fun a b => by
  have sk (x y) : M x y = -M y x := by
    have := congrFun (congrFun hM y) x
    simpa using this
  have h : ⟪D θ M a, b⟫_ℂ = -⟪a, D θ M b⟫_ℂ := by
    unfold D
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hr]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [sa y, sa x, sk y x]; ring
  unfold X
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, h, Complex.conj_I]; ring

theorem G_real (i α β) : (starRingEnd ℂ) (G i α β) = G i α β := by unfold G; exact map_intCast _ _
theorem E_real (a b c) : (starRingEnd ℂ) (E a b c) = E a b c := by unfold E; exact map_intCast _ _
theorem one_real {n : Type*} [DecidableEq n] (a b : n) : (starRingEnd ℂ) ((1 : Matrix n n ℂ) a b) = (1 : Matrix n n ℂ) a b := by
  rw [Matrix.one_apply]; split_ifs <;> simp

section
variable {θ : Idx → Module.End ℂ V} (sa : ∀ x, Sym (θ x))
include sa
theorem K_sym (p) : Sym (K θ p) := X_sym sa (Mk_skew p) fun x y => by
  simp only [Mk, Matrix.kroneckerMap_apply, map_mul, G_real, E_real]
theorem C_sym (a) : Sym (C θ a) := X_sym sa (Mc_skew a) fun x y => by
  simp only [Mc, Matrix.kroneckerMap_apply, map_mul, one_real, E_real]
theorem S_sym (i j) : Sym (S θ i j) := by
  unfold S; split_ifs with h
  · intro a b; simp
  · exact X_sym sa (Ms_skew h) fun x y => by
      simp only [Ms, Matrix.kroneckerMap_apply, map_mul, one_real, G_two, map_intCast]
theorem H_sym (x) : Sym (H (K θ) x) := fun a b => by
  unfold H
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  exact sum_congr rfl fun p _ => by rw [K_sym sa p]
end

/-! ### Infinitesimal invariance of a Gram matrix -/

section Family
variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- `Σ_e ⟪K_p w_e, K_q w_e⟫`. -/
def gr (K : κ → Module.End ℂ V) (w : ι → V) (p q : κ) : ℂ := ∑ e, ⟪K p (w e), K q (w e)⟫_ℂ

theorem gr_inv {K : κ → Module.End ℂ V} {w : ι → V} {G : Module.End ℂ V} (hG : Sym G) {m : κ → κ → ℝ} {r : ι → ι → ℝ}
    (hK : ∀ p u, G (K p u) - K p (G u) = Complex.I • ∑ q, (m p q : ℂ) • K q u)
    (hw : ∀ e, G (w e) = Complex.I • ∑ f, (r e f : ℂ) • w f) (hr : ∀ e f, r e f = -r f e) (p q : κ) :
    ∑ f, (m p f : ℂ) * gr K w f q + ∑ f, (m q f : ℂ) * gr K w p f = 0 := by
  have h (e : ι) := hG (K p (w e)) (K q (w e))
  have k (p : κ) (e : ι) : G (K p (w e)) = Complex.I • ∑ q, (m p q : ℂ) • K q (w e) + Complex.I • ∑ f, (r e f : ℂ) • K p (w f) := by
    rw [← sub_add_cancel (G (K p (w e))) (K p (G (w e))), hK, hw, map_smul, map_sum]; simp only [map_smul]
  simp only [k, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, sum_inner, inner_sum, Complex.conj_I, Complex.conj_ofReal] at h
  have s := sum_congr rfl fun e (_ : e ∈ (univ : Finset ι)) => h e
  simp only [sum_add_distrib, ← mul_sum] at s
  have a1 : ∑ e, ∑ f, (r e f : ℂ) * ⟪K p (w f), K q (w e)⟫_ℂ = -∑ e, ∑ f, (r e f : ℂ) * ⟪K p (w e), K q (w f)⟫_ℂ := by
    rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun e _ => ?_
    rw [← sum_neg_distrib]; refine sum_congr rfl fun f _ => ?_
    rw [hr f e]; push_cast; ring
  have a2 (p q) : ∑ e, ∑ f, (m p f : ℂ) * ⟪K f (w e), K q (w e)⟫_ℂ = ∑ f, (m p f : ℂ) * gr K w f q := by
    rw [sum_comm]; exact sum_congr rfl fun f _ => (mul_sum _ _ _).symm
  have a3 (p q) : ∑ e, ∑ f, (m q f : ℂ) * ⟪K p (w e), K f (w e)⟫_ℂ = ∑ f, (m q f : ℂ) * gr K w p f := by
    rw [sum_comm]; exact sum_congr rfl fun f _ => (mul_sum _ _ _).symm
  rw [a1, a2, a3] at s
  have : Complex.I * (∑ f, (m p f : ℂ) * gr K w f q + ∑ f, (m q f : ℂ) * gr K w p f) = 0 := by linear_combination -s
  exact (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
end Family

/-- Structure constants of the rotations and of the colour generators on the labels. -/
def mS (i j : Fin 9) (p q : Fin 9 × Fin 3) : ℝ := if p.2 = q.2 then (if j = p.1 ∧ i = q.1 then 4 else 0) - (if i = p.1 ∧ j = q.1 then 4 else 0) else 0
def mC (a : Fin 3) (p q : Fin 9 × Fin 3) : ℝ := if p.1 = q.1 then -2 * (eps a p.2 q.2 : ℝ) else 0

theorem mS_skew (i j p q) : mS i j p q = -mS i j q p := by
  unfold mS; simp only [eq_comm (a := q.2)]
  by_cases h : p.2 = q.2
  · rw [ite_eq_left h, ite_eq_left h]; simp only [and_comm]; ring
  · rw [ite_eq_right h, ite_eq_right h, neg_zero]
theorem mC_skew (a p q) : mC a p q = -mC a q p := by
  have h : ∀ a b c, eps a c b = -eps a b c := by decide
  unfold mC; simp only [eq_comm (a := q.1)]
  split_ifs
  · rw [h a p.2 q.2]; push_cast; ring
  · simp

section Main
variable {θ : Idx → Module.End ℂ V} (car : ∀ x y, θ x * θ y + θ y * θ x = if x = y then 1 else 0) (sa : ∀ x, Sym (θ x))
variable {v : V} (hS : ∀ i j, S θ i j v = 0) (hC : ∀ a, C θ a v = 0)

include car in
theorem S_act {i j : Fin 9} (h : i ≠ j) (p : Fin 9 × Fin 3) (u : V) :
    S θ i j (K θ p u) - K θ p (S θ i j u) = Complex.I • ∑ q, (mS i j p q : ℂ) • K θ q u := by
  obtain ⟨k, a⟩ := p
  have e := LinearMap.congr_fun (S_K car h k a) u
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at e
  rw [e]
  have r : ∑ q, (mS i j (k, a) q : ℂ) • K θ q u = (4 : ℂ) • ((if j = k then K θ (i, a) u else 0) - (if i = k then K θ (j, a) u else 0)) := by
    have t (c : Prop) [Decidable c] (l : Fin 9) : ∑ q : Fin 9 × Fin 3, (if a = q.2 then (if c ∧ l = q.1 then (4 : ℂ) else 0) else 0) • K θ q u = (4 : ℂ) • (if c then K θ (l, a) u else 0) := by
      rw [Fintype.sum_prod_type]
      rw [sum_eq_single l (fun x _ hx => sum_eq_zero fun b _ => by rw [ite_eq_right (c := c ∧ l = x) (fun w => hx w.2.symm)]; simp) (fun w => absurd (mem_univ _) w)]
      rw [sum_eq_single a (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), zero_smul]) (fun w => absurd (mem_univ _) w)]
      by_cases hc : c <;> simp [hc]
    have s (q : Fin 9 × Fin 3) : (mS i j (k, a) q : ℂ) = (if a = q.2 then (if j = k ∧ i = q.1 then (4 : ℂ) else 0) else 0) - (if a = q.2 then (if i = k ∧ j = q.1 then (4 : ℂ) else 0) else 0) := by
      unfold mS; dsimp only; split_ifs <;> push_cast <;> ring
    simp only [s, sub_smul, sum_sub_distrib]
    rw [t, t, smul_sub]
  rw [r, smul_smul]
  have w1 : (if j = k then K θ (i, a) else 0 : Module.End ℂ V) u = if j = k then K θ (i, a) u else 0 := by split_ifs <;> rfl
  have w2 : (if i = k then K θ (j, a) else 0 : Module.End ℂ V) u = if i = k then K θ (j, a) u else 0 := by split_ifs <;> rfl
  rw [w1, w2]; congr 1; ring

include car in
theorem C_act (a : Fin 3) (p : Fin 9 × Fin 3) (u : V) :
    C θ a (K θ p u) - K θ p (C θ a u) = Complex.I • ∑ q, (mC a p q : ℂ) • K θ q u := by
  obtain ⟨i, b⟩ := p
  have e := LinearMap.congr_fun (C_K car a i b) u
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sum_apply] at e
  rw [e, Fintype.sum_prod_type, sum_eq_single i (fun x _ hx => sum_eq_zero fun c _ => by unfold mC; rw [ite_eq_right (Ne.symm hx)]; simp) (fun w => absurd (mem_univ _) w)]
  simp only [mC, ite_true, smul_sum, smul_smul]
  exact sum_congr rfl fun c _ => by congr 1; push_cast; ring

theorem pick1 : ∀ a b : Fin 3, a ≠ b → ∃ d, eps a d b * eps a d b = 1 ∧ (∀ c, eps a a c = 0) ∧ ∀ c, eps a d c = if c = b then eps a d b else 0 := by decide
theorem pick2 : ∀ a b : Fin 3, a ≠ b → ∃ e, eps e a b * eps e a b = 1 ∧ (∀ c, eps e a c = if c = b then eps e a b else 0) ∧ ∀ c, eps e b c = if c = a then -eps e a b else 0 := by decide

include car sa in
/-- The Gram matrix of an invariant family is a multiple of the identity. -/
theorem scalar_gram {ι : Type*} [Fintype ι] {w : ι → V}
    (rS : Fin 9 → Fin 9 → ι → ι → ℝ) (rC : Fin 3 → ι → ι → ℝ) (kS : ∀ i j e f, rS i j e f = -rS i j f e) (kC : ∀ a e f, rC a e f = -rC a f e)
    (wS : ∀ i j, i ≠ j → ∀ e, S θ i j (w e) = Complex.I • ∑ f, (rS i j e f : ℂ) • w f)
    (wC : ∀ a e, C θ a (w e) = Complex.I • ∑ f, (rC a e f : ℂ) • w f) (p q : Fin 9 × Fin 3) :
    gr (K θ) w p q = if p = q then (∑ l, gr (K θ) w l l) / 27 else 0 := by
  set t := gr (K θ) w with ht
  have relS {i j : Fin 9} (h : i ≠ j) (k : Fin 9) (a : Fin 3) (l : Fin 9) (b : Fin 3) :
      (if j = k then t (i, a) (l, b) else 0) - (if i = k then t (j, a) (l, b) else 0) +
        ((if j = l then t (k, a) (i, b) else 0) - (if i = l then t (k, a) (j, b) else 0)) = 0 := by
    have e := gr_inv (S_sym sa i j) (S_act car h) (wS i j h) (kS i j) (k, a) (l, b)
    have r (k : Fin 9) (a : Fin 3) (g : Fin 9 × Fin 3 → ℂ) : ∑ f, (mS i j (k, a) f : ℂ) * g f = 4 * ((if j = k then g (i, a) else 0) - (if i = k then g (j, a) else 0)) := by
      have t (c : Prop) [Decidable c] (l : Fin 9) : ∑ q : Fin 9 × Fin 3, (if a = q.2 then (if c ∧ l = q.1 then (4 : ℂ) else 0) else 0) * g q = (4 : ℂ) * (if c then g (l, a) else 0) := by
        rw [Fintype.sum_prod_type]
        rw [sum_eq_single l (fun x _ hx => sum_eq_zero fun b _ => by rw [ite_eq_right (c := c ∧ l = x) (fun w => hx w.2.symm)]; simp) (fun w => absurd (mem_univ _) w)]
        rw [sum_eq_single a (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), zero_mul]) (fun w => absurd (mem_univ _) w)]
        by_cases hc : c <;> simp [hc]
      have s (q : Fin 9 × Fin 3) : (mS i j (k, a) q : ℂ) = (if a = q.2 then (if j = k ∧ i = q.1 then (4 : ℂ) else 0) else 0) - (if a = q.2 then (if i = k ∧ j = q.1 then (4 : ℂ) else 0) else 0) := by
        unfold mS; dsimp only; split_ifs <;> push_cast <;> ring
      simp only [s, sub_mul, sum_sub_distrib]
      rw [t, t, mul_sub]
    rw [r k a fun f => gr (K θ) w f (l, b), r l b fun f => gr (K θ) w (k, a) f, ← ht] at e
    linear_combination (1 / 4) * e
  have relC (a : Fin 3) (i : Fin 9) (b d : Fin 3) :
      ∑ c, (eps a b c : ℂ) * t (i, c) (i, d) + ∑ c, (eps a d c : ℂ) * t (i, b) (i, c) = 0 := by
    have e := gr_inv (C_sym sa a) (C_act car a) (wC a) (kC a) (i, b) (i, d)
    have r (b : Fin 3) (g : Fin 9 × Fin 3 → ℂ) : ∑ f, (mC a (i, b) f : ℂ) * g f = -2 * ∑ c, (eps a b c : ℂ) * g (i, c) := by
      rw [Fintype.sum_prod_type, sum_eq_single i (fun x _ hx => sum_eq_zero fun c _ => by unfold mC; rw [ite_eq_right (Ne.symm hx)]; simp) (fun w => absurd (mem_univ _) w), mul_sum]
      refine sum_congr rfl fun c _ => ?_
      unfold mC; rw [ite_eq_left rfl]; push_cast; ring
    rw [r b fun f => gr (K θ) w f (i, d), r d fun f => gr (K θ) w (i, b) f, ← ht] at e
    linear_combination (-1 / 2) * e
  -- different rows
  have z1 {i j : Fin 9} (h : i ≠ j) (a b : Fin 3) : t (i, a) (j, b) = 0 := by
    have : ∀ i j : Fin 9, ∃ m, m ≠ i ∧ m ≠ j := by decide
    obtain ⟨m, h1, h2⟩ := this i j
    have e := relS h1.symm m a j b
    rwa [ite_eq_left rfl, ite_eq_right h1.symm, ite_eq_right h2, ite_eq_right h, sub_zero, sub_zero, add_zero] at e
  have d1 {i j : Fin 9} (h : i ≠ j) (a : Fin 3) : t (i, a) (i, a) = t (j, a) (j, a) := by
    have e := relS h j a i a
    rw [ite_eq_left rfl, ite_eq_right h, ite_eq_right h.symm, ite_eq_left rfl] at e
    linear_combination e
  -- different colours
  have z2 (i : Fin 9) {a b : Fin 3} (h : a ≠ b) : t (i, a) (i, b) = 0 := by
    obtain ⟨d, h1, h2, h3⟩ := pick1 a b h
    generalize eps a d b = s at h1 h3
    have c := relC a i a d
    have h1' : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h1
    simp only [h2, h3, Int.cast_zero, zero_mul, sum_const_zero, zero_add, Int.cast_ite, ite_mul, sum_ite_eq', mem_univ, ite_true] at c
    linear_combination (s : ℂ) * c - t (i, a) (i, b) * h1'
  have d2' (i : Fin 9) {a b : Fin 3} (h : a ≠ b) : t (i, a) (i, a) = t (i, b) (i, b) := by
    obtain ⟨e, h1, h2, h3⟩ := pick2 a b h
    generalize eps e a b = s at h1 h2 h3
    have c := relC e i a b
    have h1' : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h1
    simp only [h2, h3, Int.cast_zero, zero_mul, Int.cast_ite, Int.cast_neg, ite_mul, sum_ite_eq', mem_univ, ite_true] at c
    linear_combination -(s : ℂ) * c + (t (i, b) (i, b) - t (i, a) (i, a)) * h1'
  have d2 (i : Fin 9) (a : Fin 3) : t (i, a) (i, a) = t (i, 0) (i, 0) := by
    by_cases h : a = 0
    · rw [h]
    · exact d2' i h
  have d3 (p : Fin 9 × Fin 3) : t p p = t (0, 0) (0, 0) := by
    obtain ⟨i, a⟩ := p
    rw [d2 i a]
    by_cases h : i = 0
    · rw [h]
    · exact d1 h 0
  obtain ⟨i, a⟩ := p; obtain ⟨j, b⟩ := q
  by_cases h : (i, a) = (j, b)
  · rw [ite_eq_left h, h, d3, sum_congr rfl fun l _ => d3 l, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · rw [ite_eq_right h]
    by_cases hij : i = j
    · subst hij; exact z2 i fun e => h (by rw [e])
    · exact z1 hij a b

include car sa hS hC

theorem norm_c (u : V) : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- **The first Gram form**, from the Casimir value. -/
theorem gram_one (p q : Fin 9 × Fin 3) : ⟪K θ p v, K θ q v⟫_ℂ = if p = q then ((160 / 3 * ‖v‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have h := scalar_gram car sa (w := fun _ : Unit => v) (fun _ _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun i j _ _ => by simp [hS]) (fun a _ => by simp [hC]) p q
  have s : ∑ l, gr (K θ) (fun _ : Unit => v) l l = ((1440 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    simp only [gr, univ_unique, sum_singleton]
    rw [sum_congr rfl fun l _ => K_sym sa l v (K θ l v), ← inner_sum, K2 car hS hC, inner_smul_right, norm_c car sa hS hC]
    push_cast; ring
  rw [s] at h
  simp only [gr, univ_unique, sum_singleton] at h
  rw [h]; split_ifs
  · push_cast; ring
  · rfl

/-- **The second Gram form**, summed over the inner label. -/
theorem gram_two (p q : Fin 9 × Fin 3) : ∑ e, ⟪K θ p (K θ e v), K θ q (K θ e v)⟫_ℂ = if p = q then ((1288 * (160 / 3) * ‖v‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have h := scalar_gram car sa (w := fun e => K θ e v) mS mC mS_skew mC_skew
    (fun i j hij e => by have := S_act car hij e v; rwa [hS, map_zero, sub_zero] at this)
    (fun a e => by have := C_act car a e v; rwa [hC, map_zero, sub_zero] at this) p q
  have s : ∑ l, gr (K θ) (fun e => K θ e v) l l = ((1288 * 1440 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    simp only [gr]
    rw [sum_comm]
    have e (e) : ∑ l, ⟪K θ l (K θ e v), K θ l (K θ e v)⟫_ℂ = 1288 * ((160 / 3 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_congr rfl fun l _ => K_sym sa l (K θ e v) (K θ l (K θ e v)), ← inner_sum, K2K car hS hC, inner_smul_right, gram_one car sa hS hC, ite_eq_left rfl]
    rw [sum_congr rfl fun x _ => e x, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [s] at h
  unfold gr at h
  rw [h]; split_ifs
  · push_cast; ring
  · rfl

end Main

/-! ### Invariance of the quartic form -/

theorem H_curve (K : Fin 9 × Fin 3 → Module.End ℂ V) (v : V) {γ : ℝ → Pt} {γ' : Pt} {t : ℝ} (h : ∀ p, HasDerivAt (fun t => γ t p) (γ' p) t) :
    HasDerivAt (fun t => H K (γ t) (H K (γ t) v)) (H K γ' (H K (γ t) v) + H K (γ t) (H K γ' v)) t := by
  have k (r : ℝ) (p) (w : V) : K p (r • w) = r • K p w := by rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  have e (x y : Pt) : H K x (H K y v) = ∑ p, ∑ q, (x p * y q) • K p (K q v) := by
    rw [H_apply]; refine sum_congr rfl fun p _ => ?_
    rw [H_apply, map_sum, smul_sum]
    exact sum_congr rfl fun q _ => by rw [k, smul_smul]
  simp only [e, ← sum_add_distrib, ← add_smul]
  exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ((h p).mul (h q)).smul_const _

/-- A one-parameter motion generated by the commutator with a symmetric operator that kills `v`. -/
theorem quart_const {K : Fin 9 × Fin 3 → Module.End ℂ V} {v : V} {G : Module.End ℂ V} (hG : Sym G) (hv : G v = 0) {g : Pt → Pt} {c : ℝ}
    (hg : ∀ y w, H K (g y) w = ((c : ℂ) * Complex.I) • (G (H K y w) - H K y (G w))) {γ : ℝ → Pt}
    (h : ∀ t p, HasDerivAt (fun t => γ t p) (g (γ t) p) t) (t : ℝ) : quart K v (γ t) = quart K v (γ 0) := by
  have d (t : ℝ) : HasDerivAt (fun t => quart K v (γ t)) 0 t := by
    set u := H K (γ t) (H K (γ t) v) with hu
    have h1 := H_curve K v (h t)
    have e : H K (g (γ t)) (H K (γ t) v) + H K (γ t) (H K (g (γ t)) v) = ((c : ℂ) * Complex.I) • G u := by
      rw [hg, hg, hv, map_zero, sub_zero, map_smul, ← smul_add, sub_add_cancel]
    rw [e] at h1
    have h2 := h1.inner ℂ h1
    have z : ⟪u, ((c : ℂ) * Complex.I) • G u⟫_ℂ + ⟪((c : ℂ) * Complex.I) • G u, u⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, hG u u, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [z] at h2
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2
    rw [map_zero] at h3
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change ‖_‖ ^ 2 = RCLike.re ⟪_, _⟫_ℂ
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0

section Quart
variable {θ : Idx → Module.End ℂ V} (car : ∀ x y, θ x * θ y + θ y * θ x = if x = y then 1 else 0) (sa : ∀ x, Sym (θ x))
variable {v : V} (hS : ∀ i j, S θ i j v = 0) (hC : ∀ a, C θ a v = 0)
include car

theorem H_row {i j : Fin 9} (h : i ≠ j) (y : Pt) (w : V) :
    H (K θ) (rowGen i j y) w = (((-1 / 4 : ℝ) : ℂ) * Complex.I) • (S θ i j (H (K θ) y w) - H (K θ) y (S θ i j w)) := by
  have e : S θ i j (H (K θ) y w) - H (K θ) y (S θ i j w) = ∑ p, (y p : ℂ) • ((4 * Complex.I) • ((if j = p.1 then K θ (i, p.2) w else 0) - (if i = p.1 then K θ (j, p.2) w else 0))) := by
    unfold H
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rw [← sum_sub_distrib]; refine sum_congr rfl fun p _ => ?_
    rw [← smul_sub]; congr 1
    have k := LinearMap.congr_fun (S_K car h p.1 p.2) w
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at k
    rw [k]; congr 2 <;> split_ifs <;> rfl
  rw [e, smul_sum]
  have q (p : Fin 9 × Fin 3) : (((-1 / 4 : ℝ) : ℂ) * Complex.I) • ((y p : ℂ) • ((4 * Complex.I) • ((if j = p.1 then K θ (i, p.2) w else 0) - (if i = p.1 then K θ (j, p.2) w else 0)))) =
      (if j = p.1 then (y p : ℂ) • K θ (i, p.2) w else 0) - (if i = p.1 then (y p : ℂ) • K θ (j, p.2) w else 0) := by
    rw [smul_smul, smul_smul, show ((-1 / 4 : ℝ) : ℂ) * Complex.I * (y p : ℂ) * (4 * Complex.I) = (y p : ℂ) by push_cast; linear_combination (-(y p : ℂ)) * Complex.I_mul_I, smul_sub]
    split_ifs <;> simp
  rw [sum_congr rfl fun p _ => q p, sum_sub_distrib]
  unfold H
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [Fintype.sum_eq_add i j h fun k hk => by unfold rowGen; simp [hk.1, hk.2]]
  unfold rowGen; simp only [ite_true, ite_eq_right h.symm]; push_cast; module

theorem H_col {b c : Fin 3} (h : b ≠ c) : ∃ (a : Fin 3) (r : ℝ), ∀ (y : Pt) (w : V),
    H (K θ) (colGen b c y) w = ((r : ℂ) * Complex.I) • (C θ a (H (K θ) y w) - H (K θ) y (C θ a w)) := by
  have hk : ∀ b c : Fin 3, b ≠ c → ∃ a, eps a b c * eps a b c = 1 ∧ (∀ e, eps a b e = if e = c then eps a b c else 0) ∧
      (∀ e, eps a c e = if e = b then -eps a b c else 0) ∧ ∀ d, d ≠ b → d ≠ c → ∀ e, eps a d e = 0 := by decide
  obtain ⟨a, h1, h2, h3, h4⟩ := hk b c h
  generalize eps a b c = s at h1 h2 h3
  have h1' : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h1
  refine ⟨a, -(s : ℝ) / 2, fun y w => ?_⟩
  have e : C θ a (H (K θ) y w) - H (K θ) y (C θ a w) = ∑ p, (y p : ℂ) • ((-2 * Complex.I) • ∑ d, (eps a p.2 d : ℂ) • K θ (p.1, d) w) := by
    unfold H
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rw [← sum_sub_distrib]; refine sum_congr rfl fun p _ => ?_
    obtain ⟨i, d⟩ := p
    have k := LinearMap.congr_fun (C_K car a i d) w
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sum_apply] at k
    rw [← smul_sub, k]
  have s1 (i : Fin 9) : ∑ d, (eps a b d : ℂ) • K θ (i, d) w = (s : ℂ) • K θ (i, c) w := by
    simp only [h2, Int.cast_ite, Int.cast_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  have s2 (i : Fin 9) : ∑ d, (eps a c d : ℂ) • K θ (i, d) w = -(s : ℂ) • K θ (i, b) w := by
    simp only [h3, Int.cast_ite, Int.cast_zero, Int.cast_neg, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  have s3 (i : Fin 9) (d : Fin 3) (hd : d ≠ b ∧ d ≠ c) : ∑ e, (eps a d e : ℂ) • K θ (i, e) w = 0 :=
    sum_eq_zero fun e _ => by rw [h4 d hd.1 hd.2, Int.cast_zero, zero_smul]
  rw [e]
  unfold H
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_add b c h fun k hk => by unfold colGen; simp [hk.1, hk.2],
    Fintype.sum_eq_add b c h fun k hk => by dsimp only; rw [s3 i k hk, smul_zero, smul_zero]]
  unfold colGen; simp only [ite_true, ite_eq_right h.symm]
  rw [s1, s2]
  have g1 : ((-(s : ℝ) / 2 : ℝ) : ℂ) * Complex.I * ((y (i, b) : ℂ) * (-2 * Complex.I * (s : ℂ))) = -(y (i, b) : ℂ) := by
    push_cast; linear_combination ((y (i, b) : ℂ) * (s : ℂ) * (s : ℂ)) * Complex.I_mul_I - (y (i, b) : ℂ) * h1'
  have g2 : ((-(s : ℝ) / 2 : ℝ) : ℂ) * Complex.I * ((y (i, c) : ℂ) * (-2 * Complex.I * -(s : ℂ))) = (y (i, c) : ℂ) := by
    push_cast; linear_combination (-(y (i, c) : ℂ) * (s : ℂ) * (s : ℂ)) * Complex.I_mul_I + (y (i, c) : ℂ) * h1'
  simp only [smul_add, smul_smul]
  rw [g1, g2, Complex.ofReal_neg, add_comm]

include sa hS hC

/-- **`‖H(x)H(x)v‖²` is invariant.** -/
theorem quart_inv : Inv (quart (K θ) v) where
  row i j h t x := by
    have k := quart_const (S_sym sa i j) (hS i j) (H_row car h) (γ := fun t => rowRot i j t x) (rowRot_deriv h x) t
    simpa only [rowRot_zero] using k
  col b c h t x := by
    obtain ⟨a, r, e⟩ := H_col car h
    have k := quart_const (C_sym sa a) (hC a) e (γ := fun t => colRot b c t x) (colRot_deriv h x) t
    simpa only [colRot_zero] using k

theorem quart_cont : Continuous (quart (K θ) v) := by
  have e : quart (K θ) v = fun x : Pt => ‖∑ p, ∑ q, (x p * x q) • K θ p (K θ q v)‖ ^ 2 := by
    funext x; unfold quart
    rw [H_apply]; congr 2; refine sum_congr rfl fun p _ => ?_
    rw [H_apply, map_sum, smul_sum]
    exact sum_congr rfl fun q _ => by rw [← Complex.coe_smul (x q), map_smul, Complex.coe_smul, smul_smul]
  rw [e]; fun_prop

end Quart

#print axioms gram_one
#print axioms gram_two
#print axioms quart_inv

end
end FCP.GramAction
