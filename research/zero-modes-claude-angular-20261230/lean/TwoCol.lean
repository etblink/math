import BlockForm
import TwoTab
import ArrayExpr

/-! LOCAL CANDIDATE, not qualified. A bilinear with one spare row on block states.

`QQ T d e = 2 Σ θ_{s,a} (γ_i γ_j)_{st} θ_{t,b}`, `d = (i,a)`, `e = (j,b)`; `QQ_sum` is its sixteen-term form. For `i = 1` and `j ∈ {8, 7, 0}` the two
operators of a term lie in two different blocks `2h, 2h+1` (`modes_ok`). **`two_col`**: on a configuration whose four blocks have `K` particles, the
bilinear is the sum of a part that creates one particle in each of the two blocks and a part that annihilates one in each, with the coefficients and
matrices of `TwoTab` and with the phase `gs`. The mixed terms cancel. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.TwoCol
noncomputable section
open OAI.BFSSQuantum FCP.PackedColumns FCP.BlockForm FCP.Modes FCP.DigitArrays FCP.PackOps
open FCP.ChargeProjectors (tg sg e2)
open FCP.TriangleGauge (sp b3)
open FCP.BlockArrays (nn stt ix uz ipZ cz cz_add cz_ip cz_uz uc)
open FCP.ColourSpin (Idx G u G_two)
open FCP.CasimirAlgebra (F)
open FCP.LiteralGenerators (th Dv)
open FCP.TwoTab
open Finset

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
/-- The bilinear of two labels. -/
def QQ (T : Idx → V →L[ℂ] V) (d e : Fin 9 × Fin 3) (w : V) : V := (2 : ℂ) • Dv T (F d e) w
def tw (i j : Fin 9) (s : Fin 16) : Fin 16 := tg j (tg i s)
def sx (i j : Fin 9) (s : Fin 16) : ZMod 4 := sgx i s + sgx j (tg i s)
theorem F_apply (d e : Fin 9 × Fin 3) (x y : Idx) : F d e x y = (e2 d.1 e.1 x.1 y.1 : ℂ) * if d.2 = x.2 ∧ e.2 = y.2 then 1 else 0 := by
  change (G d.1 * G e.1) x.1 y.1 * u d.2 e.2 x.2 y.2 = _; rw [G_two]; rfl
theorem QQ_sum (T : Idx → V →L[ℂ] V) (d e : Fin 9 × Fin 3) (w : V) :
    QQ T d e w = ∑ s, ip (sx d.1 e.1 s) • ((2 : ℂ) • T (s, d.2) (T (tw d.1 e.1 s, e.2) w)) := by
  unfold QQ Dv
  rw [Fintype.sum_prod_type, smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single d.2, Fintype.sum_prod_type, sum_eq_single (tw d.1 e.1 s), sum_eq_single e.2]
  · have h : F d e (s, d.2) (tw d.1 e.1 s, e.2) = ip (sx d.1 e.1 s) := by
      rw [F_apply]; dsimp only
      rw [ite_eq_left ⟨rfl, rfl⟩, mul_one]; unfold e2 tw; rw [ite_eq_left rfl]
      unfold sx; rw [ip_add, ← sgx_ip, ← sgx_ip]; push_cast; rfl
    rw [h, smul_comm]
  · intro b _ hb
    rw [F_apply]; dsimp only
    rw [ite_eq_right fun h => hb h.2.symm, mul_zero, zero_smul]
  · exact fun h => absurd (mem_univ _) h
  · intro t _ ht
    refine sum_eq_zero fun b _ => ?_
    rw [F_apply]; unfold e2; dsimp only
    rw [ite_eq_right fun h => ht h.symm, Int.cast_zero, zero_mul, zero_smul]
  · exact fun h => absurd (mem_univ _) h
  · intro a _ ha
    refine sum_eq_zero fun y _ => ?_
    rw [F_apply]; dsimp only
    rw [ite_eq_right fun h => ha h.1.symm, mul_zero, zero_smul]
  · exact fun h => absurd (mem_univ _) h
end Generic

/-! ### Terms -/
/-- Labels `(c, j, b)` of `QQ (1, c) (sp j, b)`, with their number. -/
abbrev O3 := Fin 3 × Fin 3 × Fin 3
def oi (o : O3) : ℕ := 9 * o.1.val + 3 * o.2.1.val + o.2.2.val
def tm (h : Fin 2) (p : Fin 4) (r : Fin 2) : Fin 16 := ⟨2 * (2 * h.val + p.val % 2 + 4 * (p.val / 2)) + r.val, by omega⟩
theorem tm_bij : Function.Bijective fun q : Fin 2 × Fin 4 × Fin 2 => tm q.1 q.2.1 q.2.2 := by decide +kernel
def b0 (h : Fin 2) : Fin 4 := ⟨2 * h.val, by omega⟩
def b1 (h : Fin 2) : Fin 4 := ⟨2 * h.val + 1, by omega⟩
def f0 (o : O3) (p : Fin 4) : Fin 6 := ⟨m0 (oi o) p.val % 6, Nat.mod_lt _ (by norm_num)⟩
def f1 (o : O3) (p : Fin 4) : Fin 6 := ⟨m1 (oi o) p.val % 6, Nat.mod_lt _ (by norm_num)⟩
theorem b01 : ∀ h, b0 h ≠ b1 h := by decide

theorem modes_ok : ∀ (o : O3) (h : Fin 2) (p : Fin 4) (r : Fin 2),
    (bq (tm h p r) o.1 = b0 h ∧ mo (tm h p r) o.1 = f0 o p ∧ bq (tw 1 (sp o.2.1) (tm h p r)) o.2.2 = b1 h ∧ mo (tw 1 (sp o.2.1) (tm h p r)) o.2.2 = f1 o p) ∨
    (bq (tm h p r) o.1 = b1 h ∧ mo (tm h p r) o.1 = f1 o p ∧ bq (tw 1 (sp o.2.1) (tm h p r)) o.2.2 = b0 h ∧ mo (tw 1 (sp o.2.1) (tm h p r)) o.2.2 = f0 o p) := by decide +kernel
theorem pt_fm : ∀ (μ : Fin 6) (t : B2), pt (fm μ t) = pt t + 1 := by decide +kernel

/-- The part of the exponent that depends only on the occupations. -/
def cst (o : O3) (h : Fin 2) (p : Fin 4) (r : Fin 2) (κ o0 o1 : ZMod 2) : ZMod 4 :=
  let s := tm h p r
  let t := tw 1 (sp o.2.1) s
  let q := if bq s o.1 = b0 h then (o0, o1) else (o1, o0)
  sx 1 (sp o.2.1) s + (dbl (q.2 * (t.val % 2 : ℕ)) + (t.val % 2 : ℕ) + dbl (∑ b, if b < bq t o.2.2 then κ else 0)) +
    (dbl (q.1 * (s.val % 2 : ℕ)) + (s.val % 2 : ℕ) + dbl (∑ b, if b < bq s o.1 then κ + (if b = bq t o.2.2 then 1 else 0) else 0))
/-- Both flips. -/
def fl (o : O3) (h : Fin 2) (p : Fin 4) (τ : Fin 4 → B2) : Fin 4 → B2 :=
  Function.update (Function.update τ (b0 h) (fm (f0 o p) (τ (b0 h)))) (b1 h) (fm (f1 o p) (τ (b1 h)))

theorem term_exp (o : O3) (h : Fin 2) (p : Fin 4) (r : Fin 2) (κ : ZMod 2) (τ : Fin 4 → B2) (hτ : ∀ b, pt (τ b) = κ) :
    sx 1 (sp o.2.1) (tm h p r) + (eo (tw 1 (sp o.2.1) (tm h p r)) o.2.2 τ + eo (tm h p r) o.1 (ft (tw 1 (sp o.2.1) (tm h p r)) o.2.2 τ)) =
      Uf (f0 o p) (τ (b0 h)) + Uf (f1 o p) (τ (b1 h)) + cst o h p r κ (oc (f0 o p) (τ (b0 h))) (oc (f1 o p) (τ (b1 h))) ∧
    ft (tm h p r) o.1 (ft (tw 1 (sp o.2.1) (tm h p r)) o.2.2 τ) = fl o h p τ := by
  have n := b01 h
  have up (b' : Fin 4) (μ : Fin 6) (b : Fin 4) : pt (Function.update τ b' (fm μ (τ b')) b) = κ + if b = b' then 1 else 0 := by
    by_cases e : b = b'
    · subst e; rw [Function.update_self, pt_fm, hτ, ite_eq_left rfl]
    · rw [Function.update_of_ne e, hτ, ite_eq_right e, add_zero]
  rcases modes_ok o h p r with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · constructor
    · unfold eo ft cst; dsimp only
      rw [e1, e2, e3, e4, ite_eq_left rfl, Function.update_of_ne n]
      simp only [hτ, up]; ring
    · unfold ft fl; rw [e1, e2, e3, e4, Function.update_of_ne n, Function.update_comm n]
  · constructor
    · unfold eo ft cst; dsimp only
      rw [e1, e2, e3, e4, ite_eq_right n.symm, Function.update_of_ne n.symm]
      simp only [hτ, up]; ring
    · unfold ft fl; rw [e1, e2, e3, e4, Function.update_of_ne n.symm]

/-- One bilinear on a configuration of equal parities. -/
theorem col_terms (o : O3) (κ : ZMod 2) (τ : Fin 4 → B2) (hτ : ∀ b, pt (τ b) = κ) :
    QQ th (1, o.1) (sp o.2.1, o.2.2) (Eb τ) = ∑ h, ∑ p, (∑ r, ip (Uf (f0 o p) (τ (b0 h)) + Uf (f1 o p) (τ (b1 h)) + cst o h p r κ (oc (f0 o p) (τ (b0 h))) (oc (f1 o p) (τ (b1 h))))) • Eb (fl o h p τ) := by
  rw [QQ_sum, ← tm_bij.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_smul]
  refine sum_congr rfl fun r _ => ?_
  obtain ⟨a, b⟩ := term_exp o h p r κ τ hτ
  dsimp only
  rw [pair_Eb, smul_smul, ← ip_add]; dsimp only
  rw [a, b]

#print axioms QQ_sum
#print axioms col_terms
end
end FCP.TwoCol
