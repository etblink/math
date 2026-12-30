import ArrayExpr
import RowSwap

/-! LOCAL CANDIDATE, not qualified. The source vectors as array expressions.

`gv B f z e = Σ_k z_k Σ_j (sem f e k j) e_{kj}` with Gaussian integers `z_k`. A contraction multiplies `z_k` by `2` or `2 i`
(`gv_K`); sums are formed after pulling out signs (`gv_add`); the unit checks are finite. `dd_vec`, `ee_vec`, `rr_vec`: the
bilinears and the terms of the left ordering of `H3Source` for the labels `8, 7, 0`. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.BlockArrays
noncomputable section
open OAI.BFSSQuantum FCP.DigitArrays FCP.ColourSpin FCP.H3Source FCP.RowSwap FCP.LiteralGenerators
open FCP.TriangleGauge (sp)
open Finset
open scoped InnerProductSpace

/-- Multiplication by `2` or `2 i`. -/
def mI (u : Bool) (z : ℤ × ℤ) : ℤ × ℤ := bif u then (-(2 * z.2), 2 * z.1) else (2 * z.1, 2 * z.2)
theorem cz_mI (u : Bool) (z : ℤ × ℤ) : cz (mI u z) = 2 * uc u * cz z := by
  cases u
  · change ((2 * z.1 : ℤ) : ℂ) + ((2 * z.2 : ℤ) : ℂ) * Complex.I = 2 * 1 * ((z.1 : ℂ) + z.2 * Complex.I); push_cast; ring
  · change ((-(2 * z.2) : ℤ) : ℂ) + ((2 * z.1 : ℤ) : ℂ) * Complex.I = 2 * Complex.I * ((z.1 : ℂ) + z.2 * Complex.I); push_cast; linear_combination (-2 * (z.2 : ℂ)) * Complex.I_mul_I
/-- `conj z · z'`. -/
def cj (z z' : ℤ × ℤ) : ℤ × ℤ := (z.1 * z'.1 + z.2 * z'.2, z.1 * z'.2 - z.2 * z'.1)
theorem cz_cj (z z' : ℤ × ℤ) : (starRingEnd ℂ) (cz z) * cz z' = cz (cj z z') := by
  unfold cz cj; simp only [map_add, map_mul, map_intCast, Complex.conj_I]; push_cast; linear_combination (-(z.2 : ℂ) * z'.2) * Complex.I_mul_I

/-- One contraction. -/
def o1 (a x : Fin 3) (e : Ex) : Ex := .o [(1, a, x)] e

section Gen
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
def gv (B : ℕ → ℕ → A) (f : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℤ × ℤ) (e : Ex) : A := exV B (fun k => cz (z k)) (sem f e)

theorem gv_K {K : Fin 3 → Fin 3 → A →L[ℂ] A} {B : ℕ → ℕ → A} (h : Arr K B) (f : ℕ → ℕ → ℕ → ℤ) (a x : Fin 3) (z : ℕ → ℤ × ℤ) (e : Ex) :
    K a x (gv B f z e) = gv B f (fun k => mI (un a.val x.val k) (z k)) (o1 a x e) := by
  have l := list_act h (fun k => un a.val x.val k) (fun k => cz (z k)) (sem f e) [(1, a, x)] (fun p hp k _ => by rw [List.mem_singleton.mp hp])
  unfold lcK at l
  rw [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, Int.cast_one, one_smul] at l
  unfold gv
  rw [l]
  exact exV_congr B (fun k _ => (cz_mI _ _).symm) fun _ _ => rfl

theorem gv_z {B : ℕ → ℕ → A} {f : ℕ → ℕ → ℕ → ℤ} {z z' : ℕ → ℤ × ℤ} {e : Ex} (h : ∀ k < 7, z k = z' k) : gv B f z e = gv B f z' e :=
  exV_congr B (fun k hk => by rw [h k hk]) fun _ _ => rfl
/-- Sum of two expressions whose units are integer multiples of `z`. -/
theorem gv_add {B : ℕ → ℕ → A} {f : ℕ → ℕ → ℕ → ℤ} {z z₁ z₂ : ℕ → ℤ × ℤ} (c c' : ℕ → ℤ) (e e' : Ex)
    (h : ∀ k < 7, z₁ k = (c k * (z k).1, c k * (z k).2) ∧ z₂ k = (c' k * (z k).1, c' k * (z k).2)) : gv B f z₁ e + gv B f z₂ e' = gv B f z (.s c e c' e') := by
  have p : ∀ (c : ℕ → ℤ) (z₁ : ℕ → ℤ × ℤ) (e : Ex), (∀ k < 7, z₁ k = (c k * (z k).1, c k * (z k).2)) → gv B f z₁ e = exV B (fun k => cz (z k)) fun k j => c k * sem f e k j := fun c z₁ e h => by
    rw [← exV_int]; unfold gv
    refine exV_congr B (fun k hk => ?_) fun _ _ => rfl
    rw [h k hk]; unfold cz; push_cast; ring
  rw [p c z₁ e fun k hk => (h k hk).1, p c' z₂ e' fun k hk => (h k hk).2, exV_add]; rfl
theorem gv_neg {B : ℕ → ℕ → A} {f : ℕ → ℕ → ℕ → ℤ} (z : ℕ → ℤ × ℤ) (e : Ex) : -gv B f z e = gv B f (fun k => (-(z k).1, -(z k).2)) e := by
  unfold gv; rw [← neg_one_smul ℂ, exV_scale]
  exact exV_congr B (fun k _ => by unfold cz; push_cast; ring) fun _ _ => rfl
theorem gv_sub {B : ℕ → ℕ → A} {f : ℕ → ℕ → ℕ → ℤ} {z z₁ z₂ : ℕ → ℤ × ℤ} (c c' : ℕ → ℤ) (e e' : Ex)
    (h : ∀ k < 7, z₁ k = (c k * (z k).1, c k * (z k).2) ∧ (-(z₂ k).1, -(z₂ k).2) = (c' k * (z k).1, c' k * (z k).2)) : gv B f z₁ e - gv B f z₂ e' = gv B f z (.s c e c' e') := by
  rw [sub_eq_add_neg, gv_neg]; exact gv_add c c' e e' h

/-- Inner products as integer sums. -/
theorem gv_inner {B : ℕ → ℕ → A} (hB : ∀ k < 7, ∀ k' < 7, ∀ i < DD (nn k), ∀ j < DD (nn k'), ⟪B k i, B k' j⟫_ℂ = if k = k' ∧ i = j then 1 else 0) (f : ℕ → ℕ → ℕ → ℤ) (z z' : ℕ → ℤ × ℤ) (s : ℕ → ℤ) (m : ℤ)
    (hz : ∀ k < 7, cj (z k) (z' k) = (m * s k, 0)) (e e' : Ex) : ⟪gv B f z e, gv B f z' e'⟫_ℂ = ((m * ∑ k ∈ range 7, s k * dsum k (sem f e k) (sem f e' k) : ℤ) : ℂ) := by
  unfold gv; rw [exV_inner B hB]; push_cast; rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [cz_cj, hz k (mem_range.mp hk)]; unfold cz dsum; push_cast; ring
end Gen

/-! ### The expressions -/
def σ (a x : Fin 3) (k : ℕ) : ℤ := sq (un a.val x.val k)
/-- `K_{yc}² - K_{yd}²`, over four. -/
def ddE (c d y : Fin 3) (e : Ex) : Ex := .s (σ c y) (o1 c y (o1 c y e)) (fun k => -σ d y k) (o1 d y (o1 d y e))
def eeE (c d y : Fin 3) (e : Ex) : Ex := .s (fun _ => 1) (o1 c y (o1 d y e)) (fun _ => 1) (o1 d y (o1 c y e))
/-- Unit of a product of three contractions, over eight. -/
def u3 (c d y : Fin 3) (k : ℕ) : ℤ := (mI (un c.val y.val k) (mI (un d.val y.val k) (mI (un d.val c.val k) (1, 0)))).1 / 8
/-- One term of the left ordering at `k = sp c`, over eight. -/
def rrE (c d y : Fin 3) (e : Ex) : Ex :=
  .s (fun _ => 1) (.s (σ c y) (o1 c y (o1 c y (o1 c c e))) (fun k => -σ d y k) (o1 d y (o1 d y (o1 c c e)))) (fun k => -u3 c d y k)
    (.s (fun _ => 1) (o1 c y (o1 d y (o1 d c e))) (fun _ => 1) (o1 d y (o1 c y (o1 d c e))))
/-- `Σ_a K_{ca}²`, over four. -/
def wE (c : Fin 3) (e : Ex) : Ex := .s (fun _ => 1) (.s (σ 0 c) (o1 0 c (o1 0 c e)) (σ 1 c) (o1 1 c (o1 1 c e))) (σ 2 c) (o1 2 c (o1 2 c e))
def gE (c : Fin 3) (e : Ex) : Ex := .s (fun _ => 1) (.s (fun _ => -471360) e (fun _ => 15824) (wE c e)) (fun _ => -121) (wE c (wE c e))

/-- Unit of `{K_{yc}, K_{yd}}`. -/
def z2 (c d y : Fin 3) (k : ℕ) : ℤ × ℤ := mI (un c.val y.val k) (mI (un d.val y.val k) (1, 0))

section Vec
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {T : Idx → V →L[ℂ] V} {K : Fin 3 → Fin 3 → V →L[ℂ] V} {B : ℕ → ℕ → V}
variable (h : Arr K B) (hK : ∀ a x u, Kv T (sp x, a) u = K a x u) (f : ℕ → ℕ → ℕ → ℤ) (e : Ex)
include h hK

def z1 (_ : ℕ) : ℤ × ℤ := (1, 0)
theorem dd_vec (c d y : Fin 3) : dd T c d (sp y) (gv B f z1 e) = gv B f (fun _ => (4, 0)) (ddE c d y e) := by
  unfold dd ddE
  simp only [hK, gv_K h]
  exact gv_sub _ _ _ _ (by revert c d y; decide)
theorem ee_vec (c d y : Fin 3) : ee T c d (sp y) (gv B f z1 e) = gv B f (z2 c d y) (eeE c d y e) := by
  unfold ee eeE
  simp only [hK, gv_K h]
  exact gv_add _ _ _ _ (by revert c d y; decide)
theorem rr_vec (c d y : Fin 3) : rr T c d (sp c) (sp y) (gv B f z1 e) = gv B f (fun _ => (8, 0)) (rrE c d y e) := by
  unfold rr rrE
  simp only [hK, gv_K h]
  rw [gv_sub (z := fun _ => (8, 0)) (σ c y) (fun k => -σ d y k) _ _ (by revert c d y; decide), gv_add (z := fun k => (8 * u3 c d y k, 0)) (fun _ => 1) (fun _ => 1) _ _ (by revert c d y; decide)]
  exact gv_sub _ _ _ _ (by revert c d y; decide)
theorem wk_vec (c : Fin 3) (z : ℕ → ℤ × ℤ) (hz : ∀ k, (z k).2 = 0) : Wk T (sp c) (gv B f z e) = gv B f (fun k => (4 * (z k).1, 0)) (wE c e) := by
  unfold Wk wE
  rw [Fin.sum_univ_three]
  simp only [hK, gv_K h]
  have q : ∀ (a c : Fin 3) (k : ℕ), k < 7 → mI (un a.val c.val k) (mI (un a.val c.val k) (z k)) = (σ a c k * (4 * (z k).1), σ a c k * 0) := fun a c k _ => by
    have := hz k
    generalize z k = w at this ⊢
    obtain ⟨x, y⟩ := w
    change y = 0 at this; subst this
    unfold σ sq mI
    cases un a.val c.val k <;> dsimp only [cond] <;> ext <;> dsimp only <;> ring
  rw [gv_add (z := fun k => (4 * (z k).1, 0)) (σ 0 c) (σ 1 c) _ _ (fun k hk => ⟨q 0 c k hk, q 1 c k hk⟩)]
  exact gv_add _ _ _ _ fun k hk => ⟨by ext <;> dsimp only <;> ring, q 2 c k hk⟩
end Vec

#print axioms rr_vec
#print axioms wk_vec
end
end FCP.BlockArrays
