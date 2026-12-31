import H3Source
import BetaParity

/-! LOCAL CANDIDATE, not qualified. Signed permutations of the nine spatial labels that fix the literal seed.

The quarter turns of the planes `(i, 8)` act on the contractions by `K_i ↦ -K_8`, `K_8 ↦ K_i` (`turn`), preserve inner
products and fix the seed. So every permutation of the labels is realized up to signs (`all_perms`). Two consequences for
sums over the nine labels, stated for vectors: `sum_nine`, `sum_eight`: the squared length of the sum is a combination of a few
inner products with labels in `{8, 7, 0}`. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.RowSwap
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ColourSpin FCP.CasimirAlgebra FCP.LiteralGenerators FCP.H3Source FCP.SectionParity
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open Finset
open scoped InnerProductSpace Kronecker

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem pull {β γ δ ε κ : Type*} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype κ] (s : κ → ℂ) (g : κ → β → γ → δ → ε → ℂ) (X : β → γ → δ → ε → V) :
    ∑ b, ∑ c, ∑ d, ∑ e, (∑ k, s k * g k b c d e) • X b c d e = ∑ k, s k • ∑ b, ∑ c, ∑ d, ∑ e, g k b c d e • X b c d e := by
  simp only [sum_smul, mul_smul, smul_sum]
  symm
  rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun d _ => ?_
  exact sum_comm

/-- Covariance of the contractions from the one of the Majorana operators. -/
theorem K_cov (T : Idx → V →L[ℂ] V) (U : V →L[ℂ] V) (O : Matrix (Fin 16) (Fin 16) ℝ) (S : Matrix (Fin 9) (Fin 9) ℝ) (γ : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
    (hG : ∀ l α β, G l α β = (γ l α β : ℂ)) (hU : ∀ b B w, U (T (b, B) w) = ∑ a, O a b • T (a, B) (U w)) (hO : O * O.transpose = 1) (hS : S.transpose * S = 1)
    (hγ : ∀ l, O.transpose * γ l = ∑ k, S l k • (γ k * O.transpose)) (l : Fin 9) (a : Fin 3) (w : V) : U (Kv T (l, a) w) = ∑ k, S k l • Kv T (k, a) (U w) := by
  have h1 : O * γ l * O.transpose = ∑ k, S k l • γ k := by
    have : γ l * O.transpose = O.transpose * ∑ k, S k l • γ k := by
      rw [Matrix.mul_sum]
      simp only [Matrix.mul_smul, hγ, smul_sum, smul_smul]
      rw [sum_comm]
      simp only [← sum_smul]
      have o (j : Fin 9) : ∑ i, S i l * S i j = if l = j then 1 else 0 := by
        have := congrFun (congrFun hS l) j; rwa [Matrix.mul_apply, Matrix.one_apply] at this
      simp only [o, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, hO, Matrix.one_mul]
  have e (l : Fin 9) (u : V) : Kv T (l, a) u = Complex.I • ∑ b, ∑ c, ∑ α, ∑ β, ((γ l α β : ℂ) * E a b c) • T (α, b) (T (β, c) u) := by
    rw [Kv_eq]; unfold Dv
    congr 1
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    simp only [Mk, Matrix.kroneckerMap_apply, hG]
    rw [sum_congr rfl fun α _ => sum_comm, sum_comm]
  rw [e, map_smul]
  have r : ∀ (t : ℝ) (v : V), t • v = (t : ℂ) • v := fun t v => (Complex.coe_smul t v).symm
  simp only [e, r]
  simp only [map_sum, map_smul, hU, r, smul_comm _ Complex.I, ← smul_sum]
  refine congrArg _ ?_
  have f (b c : Fin 3) : ∑ α, ∑ β, ((γ l α β : ℂ) * E a b c) • ∑ α', (O α' α : ℂ) • ∑ β', (O β' β : ℂ) • T (α', b) (T (β', c) (U w)) =
      ∑ α', ∑ β', (((O * γ l * O.transpose) α' β' : ℝ) * E a b c) • T (α', b) (T (β', c) (U w)) := by
    simp only [smul_sum, smul_smul]
    rw [sum_congr rfl fun α _ => sum_comm, sum_comm]
    refine sum_congr rfl fun α' _ => ?_
    rw [sum_congr rfl fun α _ => sum_congr rfl fun β _ => rfl, sum_congr rfl fun α _ => sum_comm, sum_comm]
    refine sum_congr rfl fun β' _ => ?_
    simp only [← sum_smul]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    push_cast
    rw [sum_mul, sum_comm]
    refine sum_congr rfl fun β _ => ?_
    rw [sum_mul, sum_mul]; exact sum_congr rfl fun α _ => by ring
  have h2 (α' β' : Fin 16) : (O * γ l * O.transpose) α' β' = ∑ k, S k l * γ k α' β' := by
    rw [h1, Matrix.sum_apply]; rfl
  simp only [f, h2]
  rw [← pull (fun k => (S k l : ℂ)) (fun k b c α β => (γ k α β : ℂ) * E a b c) fun b c α β => T (α, b) (T (β, c) (U w))]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  congr 1
  push_cast; rw [sum_mul]; exact sum_congr rfl fun k _ => by ring

theorem Kv_smul (T : Idx → V →L[ℂ] V) (z : ℂ) (p) (v : V) : Kv T p (z • v) = z • Kv T p v := by
  unfold Kv; exact map_smul _ _ _

/-! ### Signed permutations -/
/-- `U` fixes `w`, preserves inner products and permutes the contractions by `π` with signs `ε`. -/
structure Sgn (T : Idx → V →L[ℂ] V) (w : V) (U : V → V) (π : Fin 9 → Fin 9) (ε : Fin 9 → ℝ) : Prop where
  inner : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ
  add : ∀ a b, U (a + b) = U a + U b
  smul : ∀ (z : ℂ) a, U (z • a) = z • U a
  fix : U w = w
  sq : ∀ i, ε i * ε i = 1
  act : ∀ i a u, U (Kv T (i, a) u) = (ε i : ℂ) • Kv T (π i, a) (U u)

theorem Sgn.comp {T : Idx → V →L[ℂ] V} {w : V} {U U' : V → V} {π π' : Fin 9 → Fin 9} {ε ε' : Fin 9 → ℝ} (h : Sgn T w U π ε) (h' : Sgn T w U' π' ε') :
    Sgn T w (fun v => U (U' v)) (fun i => π (π' i)) (fun i => ε' i * ε (π' i)) where
  inner a b := by rw [h.inner, h'.inner]
  add a b := by rw [h'.add, h.add]
  smul z a := by rw [h'.smul, h.smul]
  fix := by rw [h'.fix, h.fix]
  sq i := by have a := h'.sq i; have b := h.sq (π' i); linear_combination a * (ε (π' i) * ε (π' i)) + b
  act i a u := by rw [h'.act, h.smul, h.act, smul_smul]; push_cast; rfl

theorem Sgn.congr {T : Idx → V →L[ℂ] V} {w : V} {U : V → V} {π π' : Fin 9 → Fin 9} {ε : Fin 9 → ℝ} (h : Sgn T w U π ε) (e : ∀ i, π' i = π i) : Sgn T w U π' ε := by
  rw [show π' = π from funext e]; exact h

/-- Every permutation is realized. -/
def Full (T : Idx → V →L[ℂ] V) (w : V) : Prop := ∀ π : Equiv.Perm (Fin 9), ∃ U ε, Sgn T w U π ε

theorem full_of_turns {T : Idx → V →L[ℂ] V} {w : V} (h : ∀ i : Fin 9, i ≠ 8 → ∃ U ε, Sgn T w U (Equiv.swap i 8) ε) : Full T w := by
  intro π
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨id, fun _ => 1, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ => by norm_num, fun i a u => by simp⟩⟩
  | swap_mul f x y hxy ih =>
    obtain ⟨U, ε, hU⟩ := ih
    have s : ∃ U ε, Sgn T w U (Equiv.swap x y) ε := by
      by_cases hx : x = 8
      · subst hx; rw [Equiv.swap_comm]; exact h y (Ne.symm hxy)
      · by_cases hy : y = 8
        · subst hy; exact h x hx
        · obtain ⟨A, α, hA⟩ := h x hx
          obtain ⟨C, β, hC⟩ := h y hy
          refine ⟨_, _, ((hA.comp hC).comp hA).congr fun i => ?_⟩
          have : ∀ x y : Fin 9, x ≠ 8 → y ≠ 8 → x ≠ y → ∀ i, Equiv.swap x y i = Equiv.swap x 8 (Equiv.swap y 8 (Equiv.swap x 8 i)) := by decide
          exact this x y hx hy hxy i
    obtain ⟨A, α, hA⟩ := s
    exact ⟨_, _, (hA.comp hU).congr fun i => rfl⟩

/-! ### The vectors of the source -/
theorem Sgn.sub {T : Idx → V →L[ℂ] V} {w : V} {U : V → V} {π : Fin 9 → Fin 9} {ε : Fin 9 → ℝ} (h : Sgn T w U π ε) (a b : V) : U (a - b) = U a - U b := by
  rw [sub_eq_add_neg, h.add, ← neg_one_smul ℂ b, h.smul, neg_one_smul, sub_eq_add_neg]
theorem Sgn.two {T : Idx → V →L[ℂ] V} {w : V} {U : V → V} {π : Fin 9 → Fin 9} {ε : Fin 9 → ℝ} (h : Sgn T w U π ε) (i : Fin 9) (a b : Fin 3) (u : V) :
    U (Kv T (i, a) (Kv T (i, b) u)) = Kv T (π i, a) (Kv T (π i, b) (U u)) := by
  have k := Kv_smul T
  rw [h.act, h.act, k, smul_smul, ← Complex.ofReal_mul, h.sq, Complex.ofReal_one, one_smul]
theorem Sgn.dd {T : Idx → V →L[ℂ] V} {w : V} {U : V → V} {π : Fin 9 → Fin 9} {ε : Fin 9 → ℝ} (h : Sgn T w U π ε) (c d : Fin 3) (i : Fin 9) : U (dd T c d i w) = dd T c d (π i) w := by
  unfold H3Source.dd; rw [h.sub, h.two, h.two, h.fix]
theorem Sgn.ee {T : Idx → V →L[ℂ] V} {w : V} {U : V → V} {π : Fin 9 → Fin 9} {ε : Fin 9 → ℝ} (h : Sgn T w U π ε) (c d : Fin 3) (i : Fin 9) : U (ee T c d i w) = ee T c d (π i) w := by
  unfold H3Source.ee; rw [h.add, h.two, h.two, h.fix]
theorem rr_smul (T : Idx → V →L[ℂ] V) (c d : Fin 3) (k i : Fin 9) (z : ℂ) (u v : V) (e : ∀ a, Kv T (k, a) u = z • Kv T (k, a) v) : rr T c d k i u = z • rr T c d k i v := by
  have m := Kv_smul T
  unfold rr; simp only [e, m, smul_sub, smul_add]
theorem Sgn.rr {T : Idx → V →L[ℂ] V} {w : V} {U : V → V} {π : Fin 9 → Fin 9} {ε : Fin 9 → ℝ} (h : Sgn T w U π ε) (c d : Fin 3) (k i : Fin 9) (u : V) :
    U (rr T c d k i u) = (ε k : ℂ) • rr T c d (π k) (π i) (U u) := by
  have m := Kv_smul T
  unfold H3Source.rr
  rw [h.sub, h.sub, h.add, h.two, h.two, h.two, h.two, h.act, h.act]
  simp only [m, smul_sub, smul_add]

/-- `Σ_a K_{ka}²`. -/
def Wk (T : Idx → V →L[ℂ] V) (k : Fin 9) (u : V) : V := ∑ a, Kv T (k, a) (Kv T (k, a) u)
theorem Sgn.Wk {T : Idx → V →L[ℂ] V} {w : V} {U : V → V} {π : Fin 9 → Fin 9} {ε : Fin 9 → ℝ} (h : Sgn T w U π ε) (k : Fin 9) (u : V) : U (Wk T k u) = RowSwap.Wk T (π k) (U u) := by
  unfold RowSwap.Wk; rw [Fin.sum_univ_three, Fin.sum_univ_three, h.add, h.add, h.two, h.two, h.two]
/-- A quadratic polynomial of `W_k` on `w`. -/
def qk (T : Idx → V →L[ℂ] V) (p q r : ℂ) (k : Fin 9) (w : V) : V := p • w + q • Wk T k w + r • Wk T k (Wk T k w)
theorem Sgn.qk {T : Idx → V →L[ℂ] V} {w : V} {U : V → V} {π : Fin 9 → Fin 9} {ε : Fin 9 → ℝ} (h : Sgn T w U π ε) (p q r : ℂ) (k : Fin 9) : U (qk T p q r k w) = RowSwap.qk T p q r (π k) w := by
  unfold RowSwap.qk; rw [h.add, h.add, h.smul, h.smul, h.smul, h.Wk, h.Wk, h.Wk, h.fix]

/-! ### Sums over the labels -/
theorem perm_two : ∀ i j i₀ j₀ : Fin 9, i ≠ j → i₀ ≠ j₀ → ∃ π : Equiv.Perm (Fin 9), π i = i₀ ∧ π j = j₀ := by
  intro i j i₀ j₀ h h₀
  refine ⟨(Equiv.swap i i₀).trans (Equiv.swap (Equiv.swap i i₀ j) j₀), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => h ((Equiv.swap i i₀).injective ((Equiv.swap_apply_left i i₀).trans e))) h₀
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
theorem perm_three (k i j i₀ j₀ : Fin 9) (h : i ≠ j) (h₀ : i₀ ≠ j₀) (hi : i ≠ k) (hj : j ≠ k) (hi₀ : i₀ ≠ k) (hj₀ : j₀ ≠ k) : ∃ π : Equiv.Perm (Fin 9), π k = k ∧ π i = i₀ ∧ π j = j₀ := by
  have a : Equiv.swap i i₀ j ≠ i₀ := fun e => h ((Equiv.swap i i₀).injective ((Equiv.swap_apply_left i i₀).trans e.symm))
  have c : Equiv.swap i i₀ k = k := Equiv.swap_apply_of_ne_of_ne hi.symm hi₀.symm
  have b : Equiv.swap i i₀ j ≠ k := fun e => hj ((Equiv.swap i i₀).injective (e.trans c.symm))
  refine ⟨(Equiv.swap i i₀).trans (Equiv.swap (Equiv.swap i i₀ j) j₀), ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, c]; exact Equiv.swap_apply_of_ne_of_ne b.symm hj₀.symm
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]; exact Equiv.swap_apply_of_ne_of_ne a.symm h₀
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- A sum of nine vectors that are permuted among themselves. -/
theorem sum_nine {f : Fin 9 → V} (hf : ∀ i j i₀ j₀ : Fin 9, i ≠ j → i₀ ≠ j₀ → ⟪f i, f j⟫_ℂ = ⟪f i₀, f j₀⟫_ℂ ∧ ⟪f i, f i⟫_ℂ = ⟪f i₀, f i₀⟫_ℂ) (h : 9 * ⟪f 8, f 8⟫_ℂ + 72 * ⟪f 8, f 7⟫_ℂ = 0) :
    ∑ i, f i = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), sum_inner]
  simp only [inner_sum]
  have r (i : Fin 9) : ∑ j, ⟪f i, f j⟫_ℂ = ⟪f 8, f 8⟫_ℂ + 8 * ⟪f 8, f 7⟫_ℂ := by
    rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun j hj => (hf i j 8 7 (ne_of_mem_erase hj).symm (by decide)).1, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by revert i; decide
    rw [(hf i j 8 7 hj (by decide)).2]; norm_num
  simp only [r, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← h]; push_cast; ring

/-- Eight vectors permuted among themselves, one vector apart. -/
theorem sum_eight {f : Fin 9 → V} {k i₀ j₀ : Fin 9} (hi₀ : i₀ ≠ k) (hj₀ : j₀ ≠ k) (h₀ : i₀ ≠ j₀) (g : V)
    (hf : ∀ i j, i ≠ j → i ≠ k → j ≠ k → ⟪f i, f j⟫_ℂ = ⟪f i₀, f j₀⟫_ℂ ∧ ⟪f i, f i⟫_ℂ = ⟪f i₀, f i₀⟫_ℂ ∧ ⟪f i, g⟫_ℂ = ⟪f i₀, g⟫_ℂ)
    (h : ⟪g, g⟫_ℂ + 8 * (⟪f i₀, g⟫_ℂ + ⟪g, f i₀⟫_ℂ) + 8 * ⟪f i₀, f i₀⟫_ℂ + 56 * ⟪f i₀, f j₀⟫_ℂ = 0) : g + ∑ i ∈ univ.erase k, f i = 0 := by
  have oth : ∀ i k : Fin 9, i ≠ k → ∃ j, i ≠ j ∧ j ≠ k := by decide
  have c : (univ.erase k).card = 8 := by rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
  have s1 : ∑ i ∈ univ.erase k, ⟪f i, g⟫_ℂ = 8 * ⟪f i₀, g⟫_ℂ := by
    rw [sum_congr rfl fun i hi => (by
      obtain ⟨j, a, b⟩ := oth i k (ne_of_mem_erase hi)
      exact (hf i j a (ne_of_mem_erase hi) b).2.2 : ⟪f i, g⟫_ℂ = ⟪f i₀, g⟫_ℂ), sum_const, c, nsmul_eq_mul]; norm_num
  have s2 : ∑ i ∈ univ.erase k, ⟪g, f i⟫_ℂ = 8 * ⟪g, f i₀⟫_ℂ := by
    rw [← inner_conj_symm g (f i₀)]
    have : ∑ i ∈ univ.erase k, ⟪g, f i⟫_ℂ = (starRingEnd ℂ) (∑ i ∈ univ.erase k, ⟪f i, g⟫_ℂ) := by
      rw [map_sum]; exact sum_congr rfl fun i _ => (inner_conj_symm g (f i)).symm
    rw [this, s1, map_mul]; congr 1; exact Complex.conj_ofNat 8
  have s3 (i : Fin 9) (hi : i ∈ univ.erase k) : ∑ j ∈ univ.erase k, ⟪f i, f j⟫_ℂ = ⟪f i₀, f i₀⟫_ℂ + 7 * ⟪f i₀, f j₀⟫_ℂ := by
    have hi' := ne_of_mem_erase hi
    obtain ⟨j, a, b⟩ := oth i k hi'
    rw [← add_sum_erase _ _ hi, (hf i j a hi' b).2.1, sum_congr rfl fun j hj => (hf i j (ne_of_mem_erase hj).symm hi' (ne_of_mem_erase (mem_of_mem_erase hj))).1, sum_const, card_erase_of_mem hi, c, nsmul_eq_mul]; norm_num
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right, sum_inner, sum_inner, inner_sum, s1, s2]
  simp only [inner_sum]
  rw [sum_congr rfl s3, sum_const, c, nsmul_eq_mul, ← h]; push_cast; ring

/-- **Traceless bilinears vanish** if two inner products balance. -/
theorem dd_zero {T : Idx → V →L[ℂ] V} {w : V} (h : Full T w) (c d : Fin 3) (e : 9 * ⟪dd T c d 8 w, dd T c d 8 w⟫_ℂ + 72 * ⟪dd T c d 8 w, dd T c d 7 w⟫_ℂ = 0) : ∑ i, dd T c d i w = 0 :=
  sum_nine (fun i j i₀ j₀ hij h₀ => by
    obtain ⟨π, a, b⟩ := perm_two i j i₀ j₀ hij h₀
    obtain ⟨U, ε, hU⟩ := h π
    exact ⟨by rw [← hU.inner, hU.dd, hU.dd, a, b], by rw [← hU.inner, hU.dd, a]⟩) e
theorem ee_zero {T : Idx → V →L[ℂ] V} {w : V} (h : Full T w) (c d : Fin 3) (e : 9 * ⟪ee T c d 8 w, ee T c d 8 w⟫_ℂ + 72 * ⟪ee T c d 8 w, ee T c d 7 w⟫_ℂ = 0) : ∑ i, ee T c d i w = 0 :=
  sum_nine (fun i j i₀ j₀ hij h₀ => by
    obtain ⟨π, a, b⟩ := perm_two i j i₀ j₀ hij h₀
    obtain ⟨U, ε, hU⟩ := h π
    exact ⟨by rw [← hU.inner, hU.ee, hU.ee, a, b], by rw [← hU.inner, hU.ee, a]⟩) e

/-- **The left ordering is one term** on a polynomial of `W_k`. -/
theorem rr_sum {T : Idx → V →L[ℂ] V} {w : V} (h : Full T w) (c d : Fin 3) {k i₀ j₀ : Fin 9} (hi₀ : i₀ ≠ k) (hj₀ : j₀ ≠ k) (h₀ : i₀ ≠ j₀) (p q r : ℂ) (g : V) (hg : g = rr T c d k k w - rr T c d k k (qk T p q r k w))
    (e : ⟪g, g⟫_ℂ + 8 * (⟪rr T c d k i₀ w, g⟫_ℂ + ⟪g, rr T c d k i₀ w⟫_ℂ) + 8 * ⟪rr T c d k i₀ w, rr T c d k i₀ w⟫_ℂ + 56 * ⟪rr T c d k i₀ w, rr T c d k j₀ w⟫_ℂ = 0) :
    ∑ i, rr T c d k i w = rr T c d k k (qk T p q r k w) := by
  have s := sum_eight (f := fun i => rr T c d k i w) hi₀ hj₀ h₀ g (fun i j hij hi hj => by
    obtain ⟨π, a, b, b'⟩ := perm_three k i j i₀ j₀ hij h₀ hi hj hi₀ hj₀
    obtain ⟨U, ε, hU⟩ := h π
    have z : (starRingEnd ℂ) (ε k : ℂ) * (ε k : ℂ) = 1 := by rw [Complex.conj_ofReal, ← Complex.ofReal_mul, hU.sq, Complex.ofReal_one]
    have g' : U g = (ε k : ℂ) • g := by
      rw [hg, hU.sub, hU.rr, hU.rr, hU.qk, hU.fix, a, smul_sub]
    have f' (l : Fin 9) : U (rr T c d k l w) = (ε k : ℂ) • rr T c d k (π l) w := by rw [hU.rr, hU.fix, a]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hU.inner, f', f', inner_smul_left, inner_smul_right, ← mul_assoc, z, one_mul, b, b']
    · rw [← hU.inner, f', inner_smul_left, inner_smul_right, ← mul_assoc, z, one_mul, b]
    · rw [← hU.inner, f', g', inner_smul_left, inner_smul_right, ← mul_assoc, z, one_mul, b]) e
  rw [← add_sum_erase _ _ (mem_univ k)]
  have t := eq_neg_of_add_eq_zero_right s
  rw [t, hg]; abel
theorem turn_sum (i : Fin 9) (hi : i ≠ 8) (l : Fin 9) (F : Fin 9 → V) :
    ∑ k, (if l = i then (if k = 8 then -1 else 0) else if l = 8 then (if k = i then 1 else 0) else if k = l then 1 else 0 : ℝ) • F k = (((if l = i then -1 else 1 : ℝ) : ℝ) : ℂ) • F (Equiv.swap i 8 l) := by
  rw [Complex.coe_smul]
  by_cases h1 : l = i
  · subst h1; simp only [ite_true, ite_smul, zero_smul, sum_ite_eq', mem_univ, Equiv.swap_apply_left]
  · by_cases h2 : l = 8
    · subst h2; simp only [h1, ite_true, ite_false, ite_smul, zero_smul, sum_ite_eq', mem_univ, Equiv.swap_apply_right]
    · simp only [h1, h2, ite_false, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
theorem turn_gen (T : Idx → V →L[ℂ] V) (w : V) (U : V →L[ℂ] V) (S : Matrix (Fin 9) (Fin 9) ℝ) (i : Fin 9) (hi : i ≠ 8) (h1 : ∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ) (h2 : U w = w)
    (hc : ∀ l a u, U (Kv T (l, a) u) = ∑ k, S k l • Kv T (k, a) (U u))
    (hS : ∀ l k, S k l = if l = i then (if k = 8 then -1 else 0) else if l = 8 then (if k = i then 1 else 0) else if k = l then 1 else 0) :
    Sgn T w (fun v => U v) (Equiv.swap i 8) (fun l => if l = i then -1 else 1) where
  inner := h1
  add a b := map_add U a b
  smul z a := map_smul U z a
  fix := h2
  sq l := by split_ifs <;> norm_num
  act l a u := by
    rw [hc]; simp only [hS]
    exact turn_sum i hi l fun k => Kv T (k, a) (U u)
end Generic

/-! ### The literal turns -/
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData

open private planeProjection rotation_trig from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD45OrbitalFiniteTurns in
theorem quarter (i : Fin 9) (hi : i ≠ 8) (l k : Fin 9) : realSpatialPlaneRotation i (Real.pi / 2) k l =
    if l = i then (if k = 8 then -1 else 0) else if l = 8 then (if k = i then 1 else 0) else if k = l then 1 else 0 := by
  rw [rotation_trig i hi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  unfold planeProjection realSpatialPlaneGenerator
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h1 : l = i
  · subst h1
    by_cases h2 : k = 8
    · subst h2; simp [hi, Ne.symm hi]
    · by_cases h3 : k = l
      · subst h3; simp [hi, Ne.symm hi]
      · simp [h2, h3, Ne.symm h2, Ne.symm h3, hi]
  · by_cases h2 : l = 8
    · subst h2
      by_cases h3 : k = i
      · subst h3; simp [hi, Ne.symm hi]
      · by_cases h4 : k = 8
        · subst h4; simp [hi, Ne.symm hi]
        · simp [h3, h4, Ne.symm h3, Ne.symm h4, hi, Ne.symm hi]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem gamma_G (l : Fin 9) (α β : Fin 16) : G l α β = ((MP).gamma l α β : ℂ) := eps_gamma l α β

/-- **The quarter turns are signed transpositions.** -/
theorem turn (i : Fin 9) (hi : i ≠ 8) : ∃ U ε, Sgn th s₀ U (Equiv.swap i 8) ε := by
  exact ⟨_, _, turn_gen th s₀ (Up i (Real.pi / 2)) (realSpatialPlaneRotation i (Real.pi / 2)) i hi (Up_inner i _) (FCP.BFSSFixed52Independent.original_fixed52_planeUnitary_fixed i hi _)
    (fun l a u => K_cov th (Up i (Real.pi / 2)) (realSpinPlaneRotation MP i (Real.pi / 2)) (realSpatialPlaneRotation i (Real.pi / 2)) (MP).gamma gamma_G
      (fun b B w => FCP.BetaParity.theta_cov i _ b B w) (realSpinPlaneRotation_orthogonal MP i _).2 (realSpatialPlaneRotation_orthogonal i _).1 (FCP.BetaParity.gamma_cov i hi _) l a u)
    (quarter i hi)⟩

/-- **All permutations of the labels**, on the literal seed. -/
theorem seed_full : Full th s₀ := full_of_turns turn

#print axioms rr_sum
#print axioms seed_full
end
end FCP.RowSwap
