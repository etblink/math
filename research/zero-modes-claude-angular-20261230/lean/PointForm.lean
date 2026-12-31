import FormSym
import OneCol

/-! LOCAL CANDIDATE, not qualified. The two totals at a diagonal integer point as short lists of inner products.

`Rn P Q x it`: one item, with the value `tI` for `Σ_e Re ⟪∂_e P, ∂_e Q⟫` and `bI` for `Σ_e Re ⟪P, B_e ∂_e Q⟫`. An item is a diagonal derivative (`dg`), a
combination of bilinears inside the blocks (`on`), a difference of diagonal derivatives (`mx`) or a combination with the spare row 1 (`tw`).
**`pt_001`, `pt_0yz`, `pt_0yy`, `pt_xyz`, `pt_xxz`, `pt_xzz`, `pt_xxx`**: both totals are the sums of the items of the list of the point, for every
Majorana representation and all pairs of fields with the relations `Al`. The multiplicities 6, 7, 8 are equal rows. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.GenAct
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.ReducedTrial FCP.LiteralGenerators FCP.CasimirAlgebra FCP.ColourSpin FCP.CarBilinear FCP.BFSSFixed52ChargeIBP
open FCP.TwoCol (QQ O3 OL LQ)
open FCP.OneCol (QL QA)
open FCP.OneTab (qd)
open FCP.LineRule (Lp)
open FCP.BlockArrays (rX)
open FCP.SeedMoments (lit)
open FCP.TriangleGauge (sp)
open scoped InnerProductSpace

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
/-- A bilinear of two labels as a linear map. -/
def Ql (T : Idx → V →L[ℂ] V) (d e : Fin 9 × Fin 3) : V →ₗ[ℂ] V := (2 : ℂ) • (DN T (F d e)).toLinearMap
theorem Ql_apply (T : Idx → V →L[ℂ] V) (d e) (w : V) : Ql T d e w = QQ T d e w := by unfold Ql QQ; rw [LinearMap.smul_apply, ← DN_apply]; rfl
/-- The numbered bilinears, and those with the spare row. -/
def Q1 (T : Idx → V →L[ℂ] V) (o : ℕ) : V →ₗ[ℂ] V := Ql T (sp (qd o).1, (qd o).2.1) (sp (qd o).2.2.1, (qd o).2.2.2)
def Q2 (T : Idx → V →L[ℂ] V) (o : O3) : V →ₗ[ℂ] V := Ql T (1, o.1) (sp o.2.1, o.2.2)

theorem F_sum (i j : Fin 9) : ∑ c, F (i, c) (j, c) = Ms i j := by
  have h : ∀ a b : Fin 3, ∑ c, u c c a b = (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := fun a b => by
    rw [Matrix.one_apply]; simp only [u_ap]
    by_cases e : a = b
    · subst e; simp
    · rw [ite_eq_right e]; exact sum_eq_zero fun c _ => ite_eq_right fun k => e (k.1.symm.trans k.2)
  ext x y; rw [Matrix.sum_apply]
  change ∑ c, (G i * G j) x.1 y.1 * u c c x.2 y.2 = (G i * G j) x.1 y.1 * (1 : Matrix (Fin 3) (Fin 3) ℂ) x.2 y.2
  rw [← mul_sum, h]
theorem DN_fsum {ι : Type*} (T : Idx → V →L[ℂ] V) (s : Finset ι) (f : ι → Rm) (w : V) : DN T (∑ i ∈ s, f i) w = ∑ i ∈ s, DN T (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, DN_zero]
  | insert a s h ih => rw [sum_insert h, sum_insert h, DN_add, ih]
/-- Row generators in bilinears. -/
theorem rel_row {T : Idx → V →L[ℂ] V} {P : Es → V} (hP : Al T P) {i j : Fin 9} (ij : i ≠ j) (x : Es) : (8 : ℝ) • fderiv ℝ P x (rowM i j x) = ∑ c, QQ T (i, c) (j, c) (P x) := by
  rw [hP.row i j ij x]; unfold Nr QQ
  simp only [← DN_apply]
  rw [← smul_sum, ← DN_fsum, F_sum, DN_smul, ← Complex.coe_smul, smul_smul]; congr 1; push_cast; norm_num
/-- Colour generators in bilinears. -/
theorem rel_col {T : Idx → V →L[ℂ] V} (hT : Maj T) {P : Es → V} (hP : Al T P) {c d : Fin 3} (cd : c ≠ d) (r : Fin 9) (x : Es) : (2 : ℝ) • fderiv ℝ P x (colM c d x) = QQ T (r, c) (r, d) (P x) := by
  have n : KB (ed (r, c)) (ed (r, d)) = (2 : ℂ) • Nc c d := by
    rw [KB_ed, F_T]; unfold Nc F; rw [smul_smul, G_sq]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
  rw [hP.col c d cd x, two_dv hT, ite_eq_right (fun h => cd (congrArg Prod.snd h)), zero_smul, add_zero]
  unfold BB; rw [n, DN_smul, ← Complex.coe_smul]; congr 1
/-- The correction operator at the point. -/
theorem BB_pt (T : Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) (v : Es) (w : V) : BB T (Lp σ) v w = ∑ a, σ a • BB T (e_ (sp a) a) v w := by
  have s : Lp σ = ∑ a, σ a • e_ (sp a) a := by
    ext ⟨k, b⟩
    change lit σ (k, b) = (∑ a, σ a • e_ (sp a) a : Es) (k, b)
    rw [show (∑ a, σ a • e_ (sp a) a : Es) (k, b) = ∑ a, σ a * (e_ (sp a) a : Es) (k, b) from by simp]
    simp only [ed_ap, mul_ite, mul_one, mul_zero]
    unfold lit; dsimp only
    rw [sum_eq_single b]
    · simp [Prod.ext_iff]
    · intro a _ h; exact ite_eq_right fun e => h (congrArg Prod.snd e).symm
    · exact fun h => absurd (mem_univ _) h
  conv_lhs => rw [s]
  exact BB_sum T univ σ _ v w

/-! ### Lists -/
theorem QA_nil (Q : ℕ → V →ₗ[ℂ] V) (w : V) : QA Q [] w = 0 := rfl
theorem QA_cons (Q : ℕ → V →ₗ[ℂ] V) (e : ℤ × ℕ) (L : QL) (w : V) : QA Q (e :: L) w = (e.1 : ℝ) • Q e.2 w + QA Q L w := by
  unfold QA; rw [List.map_cons, List.sum_cons, ← Complex.coe_smul]; push_cast; rfl
theorem QA_app (Q : ℕ → V →ₗ[ℂ] V) (L L' : QL) (w : V) : QA Q (L ++ L') w = QA Q L w + QA Q L' w := by unfold QA; rw [List.map_append, List.sum_append]
/-- Multiples of a list. -/
def mL (z : ℤ) (L : QL) : QL := L.map fun e => (z * e.1, e.2)
theorem QA_mL (Q : ℕ → V →ₗ[ℂ] V) (z : ℤ) (w : V) : ∀ L : QL, QA Q (mL z L) w = (z : ℝ) • QA Q L w
  | [] => by unfold mL; rw [List.map_nil, QA_nil, smul_zero]
  | e :: L => by
    have ih := QA_mL Q z w L
    unfold mL at ih ⊢; rw [List.map_cons, QA_cons, QA_cons, ih, smul_add, smul_smul]; congr 2; push_cast; ring
/-- The three bilinears of `S`, `d < c`. -/
def LS (d c : Fin 3) : QL := [(1, 9 * d.val + 3 * c.val + d.val), (-1, 9 * c.val + 3 * d.val + c.val), (1, 13 * (3 - d.val - c.val))]
def LJ (c d : Fin 3) : QL := [(1, 9 * c.val + 3 * c.val + d.val)]
/-- The correction operator for the direction `(sp i, c)`; zero entries are left out. -/
def LB (X : Fin 3 → ℤ) (i c : Fin 3) : QL := ((List.finRange 3).filter fun a => decide (X a ≠ 0 ∧ ¬ (a = i ∧ a = c))).map fun a => (X a, 9 * a.val + 3 * i.val + c.val)

theorem QQ_neg {T : Idx → V →L[ℂ] V} (hT : Maj T) {d e : Fin 9 × Fin 3} (h : d ≠ e) (w : V) : QQ T d e w = -QQ T e d w := by
  rw [two_dv hT, two_dv hT, ite_eq_right h, ite_eq_right h.symm, zero_smul, add_zero, add_zero]
  unfold BB; rw [KB_swap, DN_neg]
theorem Q1_qd (T : Idx → V →L[ℂ] V) (o : ℕ) {a b c d : Fin 3} (h : qd o = (a, b, c, d)) (w : V) : Q1 T o w = QQ T (sp a, b) (sp c, d) w := by unfold Q1; rw [h, Ql_apply]
theorem qd_ok : ∀ a i c : Fin 3, ¬ (a = i ∧ a = c) → qd (9 * a.val + 3 * i.val + c.val) = (a, a, i, c) := by decide
theorem qd_s : ∀ d c : Fin 3, d < c → ∃ e, e ≠ d ∧ e ≠ c ∧ qd (13 * (3 - d.val - c.val)) = (d, e, c, e) := by decide
theorem QA_LS {T : Idx → V →L[ℂ] V} (hT : Maj T) {d c : Fin 3} (dc : d < c) (w : V) : QA (Q1 T) (LS d c) w = ∑ b, QQ T (sp d, b) (sp c, b) w := by
  obtain ⟨e, h1, h2, h3⟩ := qd_s d c dc
  have h : d ≠ c := ne_of_lt dc
  unfold LS; rw [QA_cons, QA_cons, QA_cons, QA_nil, Q1_qd T _ (qd_ok d c d fun k => h k.1), Q1_qd T _ (qd_ok c d c fun k => h k.1.symm), Q1_qd T _ h3,
    QQ_neg hT (d := (sp c, c)) (fun k => sp_ne c d h.symm (congrArg Prod.fst k))]
  have s : (univ : Finset (Fin 3)) = {d, c, e} := by revert h h1 h2; fin_cases d <;> fin_cases c <;> fin_cases e <;> decide
  rw [s, sum_insert (by simp [h, h1.symm]), sum_insert (by simp [h2.symm]), sum_singleton]; push_cast
  rw [one_smul, one_smul, neg_one_smul, neg_neg, add_zero]
theorem QA_LJ {T : Idx → V →L[ℂ] V} {c d : Fin 3} (cd : c ≠ d) (w : V) : QA (Q1 T) (LJ c d) w = QQ T (sp c, c) (sp c, d) w := by
  unfold LJ; rw [QA_cons, QA_nil, Q1_qd T _ (qd_ok c c d fun k => cd k.2)]; push_cast; rw [one_smul, add_zero]
theorem QA_LB {T : Idx → V →L[ℂ] V} (hT : Maj T) (X : Fin 3 → ℤ) (i c : Fin 3) (w : V) : QA (Q1 T) (LB X i c) w = BB T (Lp (rX X)) (e_ (sp i) c) w := by
  have inj : ∀ a b : Fin 3, sp a = sp b → a = b := by decide
  have t (a : Fin 3) (L : QL) : QA (Q1 T) ((if X a ≠ 0 ∧ ¬ (a = i ∧ a = c) then [(X a, 9 * a.val + 3 * i.val + c.val)] else []) ++ L) w = rX X a • BB T (e_ (sp a) a) (e_ (sp i) c) w + QA (Q1 T) L w := by
    by_cases h : a = i ∧ a = c
    · rw [ite_eq_right (fun k => k.2 h), List.nil_append]; obtain ⟨rfl, rfl⟩ := h; rw [BB_self, smul_zero, zero_add]
    · by_cases z : X a = 0
      · rw [ite_eq_right (fun k => k.1 z), List.nil_append]; unfold rX; rw [z, Int.cast_zero, zero_smul, zero_add]
      · rw [ite_eq_left ⟨z, h⟩, List.singleton_append, QA_cons, Q1_qd T _ (qd_ok a i c h), two_dv hT, ite_eq_right, zero_smul, add_zero]; rfl
        intro k; exact h ⟨inj a i (congrArg Prod.fst k), congrArg Prod.snd k⟩
  have l : LB X i c = (if X 0 ≠ 0 ∧ ¬ (0 = i ∧ 0 = c) then [(X 0, 9 * (0 : Fin 3).val + 3 * i.val + c.val)] else []) ++ ((if X 1 ≠ 0 ∧ ¬ (1 = i ∧ 1 = c) then [(X 1, 9 * (1 : Fin 3).val + 3 * i.val + c.val)] else []) ++
      ((if X 2 ≠ 0 ∧ ¬ (2 = i ∧ 2 = c) then [(X 2, 9 * (2 : Fin 3).val + 3 * i.val + c.val)] else []) ++ [])) := by
    unfold LB; rw [show List.finRange 3 = [0, 1, 2] by decide]
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
    split_ifs <;> rfl
  rw [l, t, t, t, QA_nil, BB_pt, Fin.sum_univ_three, add_zero, add_assoc]

/-- The spare row. -/
def SL (c : Fin 3) : OL := [(1, (0, c, 0)), (1, (1, c, 1)), (1, (2, c, 2))]
def BL (X : Fin 3 → ℤ) (c : Fin 3) : OL := [(X 0, (c, 0, 0)), (X 1, (c, 1, 1)), (X 2, (c, 2, 2))]
theorem LQ_three (T : Idx → V →L[ℂ] V) (a b c : ℤ) (x y z : O3) (w : V) : LQ (Q2 T) [(a, x), (b, y), (c, z)] w = (a : ℝ) • QQ T (1, x.1) (sp x.2.1, x.2.2) w + ((b : ℝ) • QQ T (1, y.1) (sp y.2.1, y.2.2) w + (c : ℝ) • QQ T (1, z.1) (sp z.2.1, z.2.2) w) := by
  unfold LQ; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← Complex.coe_smul]
  unfold Q2; rw [Ql_apply, Ql_apply, Ql_apply]; push_cast; rfl
theorem LQ_SL (T : Idx → V →L[ℂ] V) (c : Fin 3) (w : V) : LQ (Q2 T) (SL c) w = ∑ b, QQ T (1, b) (sp c, b) w := by
  unfold SL; rw [LQ_three, Fin.sum_univ_three]; push_cast; rw [one_smul, one_smul, one_smul, add_assoc]
theorem LQ_BL {T : Idx → V →L[ℂ] V} (hT : Maj T) (X : Fin 3 → ℤ) (c : Fin 3) (w : V) : LQ (Q2 T) (BL X c) w = -BB T (Lp (rX X)) (e_ 1 c) w := by
  have k (a : Fin 3) : QQ T (1, c) (sp a, a) w = -BB T (e_ (sp a) a) (e_ 1 c) w := by
    have n : (1, c) ≠ (sp a, a) := fun e => (by decide : ∀ a, (1 : Fin 9) ≠ sp a) a (congrArg Prod.fst e)
    rw [two_dv hT, ite_eq_right n, zero_smul, add_zero]; unfold BB; rw [KB_swap, DN_neg]
  unfold BL; rw [LQ_three, BB_pt, Fin.sum_univ_three]; dsimp only
  rw [k, k, k]; unfold rX; simp only [smul_neg]; abel

/-! ### Directions -/
variable {T : Idx → V →L[ℂ] V} {P Q : Es → V}
/-- Mixed directions from the rotations. -/
theorem dir_S (hT : Maj T) (hP : Al T P) (X : Fin 3 → ℤ) {d c : Fin 3} (dc : d < c) :
    (8 : ℝ) • ((X c : ℝ) • fderiv ℝ P (Lp (rX X)) (e_ (sp d) c) - (X d : ℝ) • fderiv ℝ P (Lp (rX X)) (e_ (sp c) d)) = QA (Q1 T) (LS d c) (P (Lp (rX X))) := by
  rw [QA_LS hT dc, ← rel_row hP (sp_ne d c (ne_of_lt dc)), rows_pt _ (ne_of_lt dc), map_sub, map_smul, map_smul]; rfl
theorem dir_J (hT : Maj T) (hP : Al T P) (X : Fin 3 → ℤ) {c d : Fin 3} (cd : c ≠ d) :
    (2 : ℝ) • ((X d : ℝ) • fderiv ℝ P (Lp (rX X)) (e_ (sp d) c) - (X c : ℝ) • fderiv ℝ P (Lp (rX X)) (e_ (sp c) d)) = QA (Q1 T) (LJ c d) (P (Lp (rX X))) := by
  rw [QA_LJ cd, ← rel_col hT hP cd (sp c), cols_pt _ cd, map_sub, map_smul, map_smul]; rfl
theorem dir_sp (hP : Al T P) (X : Fin 3 → ℤ) (c : Fin 3) : ((8 * X c : ℤ) : ℝ) • fderiv ℝ P (Lp (rX X)) (e_ 1 c) = LQ (Q2 T) (SL c) (P (Lp (rX X))) := by
  have l : ∀ a, lit (rX X) (1, a) = 0 := spare_lit _ (by decide)
  rw [LQ_SL, ← rel_row hP ((by decide : ∀ c, (1 : Fin 9) ≠ sp c) c), row_pt _ (l c) l, map_smul, smul_smul]; push_cast; rfl
/-- Lists of the two mixed directions, `d < c`, entries of different size. -/
def LE (X : Fin 3 → ℤ) (d c : Fin 3) : QL := mL (X c) (LS d c) ++ mL (-4 * X d) (LJ c d)
def LF (X : Fin 3 → ℤ) (d c : Fin 3) : QL := mL (X d) (LS d c) ++ mL (-4 * X c) (LJ c d)
theorem dir_E (hT : Maj T) (hP : Al T P) (X : Fin 3 → ℤ) {d c : Fin 3} (dc : d < c) : ((8 * (X c ^ 2 - X d ^ 2) : ℤ) : ℝ) • fderiv ℝ P (Lp (rX X)) (e_ (sp d) c) = QA (Q1 T) (LE X d c) (P (Lp (rX X))) := by
  unfold LE; rw [QA_app, QA_mL, QA_mL, ← dir_S hT hP X dc, ← dir_J hT hP X (ne_of_gt dc)]; push_cast; module
theorem dir_F (hT : Maj T) (hP : Al T P) (X : Fin 3 → ℤ) {d c : Fin 3} (dc : d < c) : ((8 * (X c ^ 2 - X d ^ 2) : ℤ) : ℝ) • fderiv ℝ P (Lp (rX X)) (e_ (sp c) d) = QA (Q1 T) (LF X d c) (P (Lp (rX X))) := by
  unfold LF; rw [QA_app, QA_mL, QA_mL, ← dir_S hT hP X dc, ← dir_J hT hP X (ne_of_gt dc)]; push_cast; module

/-! ### Items -/
inductive It
  | dg (m : ℕ) (a : Fin 3) (B : QL)
  | on (m r : ℤ) (L B : QL)
  | mx (d c : Fin 3) (B : QL)
  | tw (m r : ℤ) (L B : OL)
def tI (T : Idx → V →L[ℂ] V) (P Q : Es → V) (x : Es) : It → ℝ
  | .dg m a _ => m * rp (fderiv ℝ P x (e_ (sp a) a)) (fderiv ℝ Q x (e_ (sp a) a))
  | .on m r L _ => (m / (2 * r ^ 2)) * rp (QA (Q1 T) L (P x)) (QA (Q1 T) L (Q x))
  | .mx d c _ => (1 / 2) * rp (fderiv ℝ P x (e_ (sp c) c) - fderiv ℝ P x (e_ (sp d) d)) (fderiv ℝ Q x (e_ (sp c) c) - fderiv ℝ Q x (e_ (sp d) d))
  | .tw m r L _ => (m / r ^ 2) * rp (LQ (Q2 T) L (P x)) (LQ (Q2 T) L (Q x))
def bI (T : Idx → V →L[ℂ] V) (P Q : Es → V) (x : Es) : It → ℝ
  | .dg m a B => -m * rp (QA (Q1 T) B (P x)) (fderiv ℝ Q x (e_ (sp a) a))
  | .on m r L B => (-m / (2 * r)) * rp (QA (Q1 T) B (P x)) (QA (Q1 T) L (Q x))
  | .mx d c B => (-1 / 2) * rp (QA (Q1 T) B (P x)) (fderiv ℝ Q x (e_ (sp c) c) - fderiv ℝ Q x (e_ (sp d) d))
  | .tw m r L B => (m / r) * rp (LQ (Q2 T) B (P x)) (LQ (Q2 T) L (Q x))

theorem v_of {r : ℝ} (h : r ≠ 0) {a b : V} (e : r • a = b) : a = r⁻¹ • b := by rw [← e, smul_smul, inv_mul_cancel₀ h, one_smul]
theorem it_dg (hT : Maj T) (X : Fin 3 → ℤ) (m : ℕ) (a : Fin 3) : (m : ℝ) * Dg.g (tf P Q (Lp (rX X))) (sp a) a = tI T P Q (Lp (rX X)) (.dg m a (LB X a a)) ∧ (m : ℝ) * Dg.g (bf T P Q (Lp (rX X))) (sp a) a = bI T P Q (Lp (rX X)) (.dg m a (LB X a a)) := by
  refine ⟨rfl, ?_⟩
  unfold Dg.g bI; dsimp only; rw [bf_left hT, QA_LB hT]; ring
/-- A direction inside the blocks. -/
theorem it_on (hT : Maj T) (X : Fin 3 → ℤ) (m r : ℤ) (hr : r ≠ 0) (i c : Fin 3) (L : QL) (hP : (r : ℝ) • fderiv ℝ P (Lp (rX X)) (e_ (sp i) c) = QA (Q1 T) L (P (Lp (rX X))))
    (hQ : (r : ℝ) • fderiv ℝ Q (Lp (rX X)) (e_ (sp i) c) = QA (Q1 T) L (Q (Lp (rX X)))) :
    (m : ℝ) * Dg.g (tf P Q (Lp (rX X))) (sp i) c = tI T P Q (Lp (rX X)) (.on (2 * m) r L (LB X i c)) ∧ (m : ℝ) * Dg.g (bf T P Q (Lp (rX X))) (sp i) c = bI T P Q (Lp (rX X)) (.on (2 * m) r L (LB X i c)) := by
  have r0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  constructor
  · unfold Dg.g tI tf; dsimp only; rw [v_of r0 hP, v_of r0 hQ, rp_smul_left, rp_smul_right]; push_cast; field_simp
  · unfold Dg.g bI; dsimp only; rw [bf_left hT, QA_LB hT, v_of r0 hQ, rp_smul_right]; push_cast; field_simp
theorem it_tw (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) (m : ℤ) (c : Fin 3) (hc : X c ≠ 0) :
    (m : ℝ) * Dg.g (tf P Q (Lp (rX X))) 1 c = tI T P Q (Lp (rX X)) (.tw m (8 * X c) (SL c) (BL X c)) ∧ (m : ℝ) * Dg.g (bf T P Q (Lp (rX X))) 1 c = bI T P Q (Lp (rX X)) (.tw m (8 * X c) (SL c) (BL X c)) := by
  have r0 : ((8 * X c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero (by norm_num) hc
  constructor
  · unfold Dg.g tI tf; dsimp only; rw [v_of r0 (dir_sp hP X c), v_of r0 (dir_sp hQ X c), rp_smul_left, rp_smul_right]; field_simp
  · unfold Dg.g bI; dsimp only; rw [bf_left hT, LQ_BL hT, v_of r0 (dir_sp hQ X c), rp_smul_right, rp_neg_l]; field_simp
/-- Two items for a pair of equal entries. -/
theorem it_eq (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) {d c : Fin 3} (dc : d < c) (e : X d = X c) (hc : X c ≠ 0) :
    Dg.g (tf P Q (Lp (rX X))) (sp d) c + Dg.g (tf P Q (Lp (rX X))) (sp c) d = tI T P Q (Lp (rX X)) (.mx d c (LB X c c ++ mL (-1) (LB X d d))) + tI T P Q (Lp (rX X)) (.on 1 (8 * X c) (LS d c) (LB X d c ++ mL (-1) (LB X c d))) ∧
    Dg.g (bf T P Q (Lp (rX X))) (sp d) c + Dg.g (bf T P Q (Lp (rX X))) (sp c) d = bI T P Q (Lp (rX X)) (.mx d c (LB X c c ++ mL (-1) (LB X d d))) + bI T P Q (Lp (rX X)) (.on 1 (8 * X c) (LS d c) (LB X d c ++ mL (-1) (LB X c d))) := by
  have r0 : ((8 * X c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero (by norm_num) hc
  have s {R : Es → V} (hR : Al T R) : ((8 * X c : ℤ) : ℝ) • (fderiv ℝ R (Lp (rX X)) (e_ (sp d) c - e_ (sp c) d)) = QA (Q1 T) (LS d c) (R (Lp (rX X))) := by
    rw [← dir_S hT hR X dc, e, map_sub]; push_cast; module
  have ne : d ≠ c := ne_of_lt dc
  have e' : rX X d = rX X c := by unfold rX; rw [e]
  have b2 (u v : Es) (w : V) : BB T (Lp (rX X)) (u - v) w = BB T (Lp (rX X)) u w + ((-1 : ℤ) : ℝ) • BB T (Lp (rX X)) v w := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v, BB_add_right, BB_smul_right]; push_cast; rfl
  constructor
  · rw [(tf_Dg hT hP hQ (rX X)).pair_eq ne e']; unfold tI tf; dsimp only
    rw [v_of r0 (s hP), v_of r0 (s hQ), rp_smul_left, rp_smul_right, map_sub, map_sub]; push_cast; field_simp
  · rw [(bf_Dg hT hP hQ (rX X)).pair_eq ne e']; unfold bI; dsimp only
    rw [bf_left hT, bf_left hT, v_of r0 (s hQ), rp_smul_right, QA_app, QA_app, QA_mL, QA_mL, QA_LB hT, QA_LB hT, QA_LB hT, QA_LB hT, ← b2, ← b2, map_sub]; push_cast; field_simp

/-! ### Points -/
def sT (T : Idx → V →L[ℂ] V) (P Q : Es → V) (x : Es) (L : List It) : ℝ := (L.map (tI T P Q x)).sum
def sB (T : Idx → V →L[ℂ] V) (P Q : Es → V) (x : Es) (L : List It) : ℝ := (L.map (bI T P Q x)).sum
/-- Both totals. -/
def Tot (T : Idx → V →L[ℂ] V) (P Q : Es → V) (X : Fin 3 → ℤ) (L : List It) : Prop :=
  (∑ e, tf P Q (Lp (rX X)) (ed e) (ed e) = sT T P Q (Lp (rX X)) L) ∧ ∑ e, bf T P Q (Lp (rX X)) (ed e) (ed e) = sB T P Q (Lp (rX X)) L
def iS (X : Fin 3 → ℤ) (m : ℤ) (c : Fin 3) : It := .tw m (8 * X c) (SL c) (BL X c)
def iD (X : Fin 3 → ℤ) (m : ℕ) (a : Fin 3) : It := .dg m a (LB X a a)
/-- Pair with a zero entry `z`. -/
def iZ (X : Fin 3 → ℤ) (m : ℤ) (z c : Fin 3) : It := .on (2 * m) (8 * X c) (LS z c) (LB X z c)
def iJ (X : Fin 3 → ℤ) (z c : Fin 3) : It := .on (2 * 1) (2 * X c) (LJ z c) (LB X c z)
def iN (X : Fin 3 → ℤ) (d c : Fin 3) : List It := [.on (2 * 1) (8 * (X c ^ 2 - X d ^ 2)) (LE X d c) (LB X d c), .on (2 * 1) (8 * (X c ^ 2 - X d ^ 2)) (LF X d c) (LB X c d)]
def iE (X : Fin 3 → ℤ) (d c : Fin 3) : List It := [.mx d c (LB X c c ++ mL (-1) (LB X d d)), .on 1 (8 * X c) (LS d c) (LB X d c ++ mL (-1) (LB X c d))]

theorem p_Z (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) (m : ℤ) {z c : Fin 3} (zc : z < c) (h0 : X z = 0) (hc : X c ≠ 0) :
    (m : ℝ) * Dg.g (tf P Q (Lp (rX X))) (sp z) c = tI T P Q (Lp (rX X)) (iZ X m z c) ∧ (m : ℝ) * Dg.g (bf T P Q (Lp (rX X))) (sp z) c = bI T P Q (Lp (rX X)) (iZ X m z c) := by
  have s {R : Es → V} (hR : Al T R) : ((8 * X c : ℤ) : ℝ) • fderiv ℝ R (Lp (rX X)) (e_ (sp z) c) = QA (Q1 T) (LS z c) (R (Lp (rX X))) := by
    rw [← dir_S hT hR X zc, h0]; push_cast; module
  exact it_on hT X m _ (mul_ne_zero (by norm_num) hc) z c _ (s hP) (s hQ)
theorem p_J (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) {z c : Fin 3} (zc : z < c) (h0 : X z = 0) (hc : X c ≠ 0) :
    Dg.g (tf P Q (Lp (rX X))) (sp c) z = tI T P Q (Lp (rX X)) (iJ X z c) ∧ Dg.g (bf T P Q (Lp (rX X))) (sp c) z = bI T P Q (Lp (rX X)) (iJ X z c) := by
  have s {R : Es → V} (hR : Al T R) : ((2 * X c : ℤ) : ℝ) • fderiv ℝ R (Lp (rX X)) (e_ (sp c) z) = QA (Q1 T) (LJ z c) (R (Lp (rX X))) := by
    rw [← dir_J hT hR X (ne_of_lt zc), h0]; push_cast; module
  have k := it_on hT X 1 _ (mul_ne_zero (by norm_num) hc) c z _ (s hP) (s hQ)
  rw [Int.cast_one, one_mul, one_mul] at k; exact k
theorem p_N (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) {d c : Fin 3} (dc : d < c) (h : X c ^ 2 - X d ^ 2 ≠ 0) :
    Dg.g (tf P Q (Lp (rX X))) (sp d) c + Dg.g (tf P Q (Lp (rX X))) (sp c) d = sT T P Q (Lp (rX X)) (iN X d c) ∧ Dg.g (bf T P Q (Lp (rX X))) (sp d) c + Dg.g (bf T P Q (Lp (rX X))) (sp c) d = sB T P Q (Lp (rX X)) (iN X d c) := by
  have k := it_on hT X 1 _ (mul_ne_zero (by norm_num) h) d c _ (dir_E hT hP X dc) (dir_E hT hQ X dc)
  have k' := it_on hT X 1 _ (mul_ne_zero (by norm_num) h) c d _ (dir_F hT hP X dc) (dir_F hT hQ X dc)
  rw [Int.cast_one, one_mul, one_mul] at k k'
  unfold sT sB iN; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact ⟨by rw [k.1, k'.1], by rw [k.2, k'.2]⟩
theorem p_E (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) {d c : Fin 3} (dc : d < c) (e : X d = X c) (hc : X c ≠ 0) :
    Dg.g (tf P Q (Lp (rX X))) (sp d) c + Dg.g (tf P Q (Lp (rX X))) (sp c) d = sT T P Q (Lp (rX X)) (iE X d c) ∧ Dg.g (bf T P Q (Lp (rX X))) (sp d) c + Dg.g (bf T P Q (Lp (rX X))) (sp c) d = sB T P Q (Lp (rX X)) (iE X d c) := by
  unfold sT sB iE; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact it_eq hT hP hQ X dc e hc
theorem sT_app (x : Es) (L L' : List It) : sT T P Q x (L ++ L') = sT T P Q x L + sT T P Q x L' := by unfold sT; rw [List.map_append, List.sum_append]
theorem sB_app (x : Es) (L L' : List It) : sB T P Q x (L ++ L') = sB T P Q x L + sB T P Q x L' := by unfold sB; rw [List.map_append, List.sum_append]
theorem sT_cons (x : Es) (i : It) (L : List It) : sT T P Q x (i :: L) = tI T P Q x i + sT T P Q x L := by unfold sT; rw [List.map_cons, List.sum_cons]
theorem sB_cons (x : Es) (i : It) (L : List It) : sB T P Q x (i :: L) = bI T P Q x i + sB T P Q x L := by unfold sB; rw [List.map_cons, List.sum_cons]
theorem sT_nil (x : Es) : sT T P Q x [] = 0 := rfl
theorem sB_nil (x : Es) : sB T P Q x [] = 0 := rfl

/-- Entries `0, 0, x`. -/
theorem pt_001 (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) (h0 : X 0 = 0) (h1 : X 1 = 0) (h2 : X 2 ≠ 0) :
    Tot T P Q X [iD X 8 0, iD X 8 1, iD X 1 2, iZ X 8 0 2, iJ X 0 2, iJ X 1 2] := by
  have z0 : rX X 0 = 0 := by unfold rX; rw [h0, Int.cast_zero]
  have z1 : rX X 1 = 0 := by unfold rX; rw [h1, Int.cast_zero]
  have key (f) (h : Dg (rX X) f) : ∑ e : Fin 9 × Fin 3, f (ed e) (ed e) = ((8 : ℕ) : ℝ) * Dg.g f (sp 0) 0 + (((8 : ℕ) : ℝ) * Dg.g f (sp 1) 1 + (((1 : ℕ) : ℝ) * Dg.g f (sp 2) 2 + (((8 : ℤ) : ℝ) * Dg.g f (sp 0) 2 + (Dg.g f (sp 2) 0 + (Dg.g f (sp 2) 1 + 0))))) := by
    rw [h.total, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, ← h.zero z0 0, ← h.zero z1 0, ← h.zero z0 1, ← h.zero z1 1, ← h.zero z0 2, ← h.zero z1 2]; push_cast; ring
  constructor
  · rw [key _ (tf_Dg hT hP hQ _), (it_dg hT X 8 0).1, (it_dg hT X 8 1).1, (it_dg hT X 1 2).1, (p_Z hT hP hQ X 8 (by decide) h0 h2).1, (p_J hT hP hQ X (by decide) h0 h2).1, (p_J hT hP hQ X (by decide) h1 h2).1]; rfl
  · rw [key _ (bf_Dg hT hP hQ _), (it_dg hT X 8 0).2, (it_dg hT X 8 1).2, (it_dg hT X 1 2).2, (p_Z hT hP hQ X 8 (by decide) h0 h2).2, (p_J hT hP hQ X (by decide) h0 h2).2, (p_J hT hP hQ X (by decide) h1 h2).2]; rfl
/-- Entries `0, y, z`, different. -/
theorem pt_0yz (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) (h0 : X 0 = 0) (h1 : X 1 ≠ 0) (h2 : X 2 ≠ 0) (h : X 2 ^ 2 - X 1 ^ 2 ≠ 0) :
    Tot T P Q X ([iD X 7 0, iD X 1 1, iD X 1 2, iZ X 7 0 1, iZ X 7 0 2, iJ X 0 1, iJ X 0 2] ++ iN X 1 2) := by
  have z0 : rX X 0 = 0 := by unfold rX; rw [h0, Int.cast_zero]
  have key (f) (h : Dg (rX X) f) : ∑ e : Fin 9 × Fin 3, f (ed e) (ed e) = ((7 : ℕ) : ℝ) * Dg.g f (sp 0) 0 + (((1 : ℕ) : ℝ) * Dg.g f (sp 1) 1 + (((1 : ℕ) : ℝ) * Dg.g f (sp 2) 2 + (((7 : ℤ) : ℝ) * Dg.g f (sp 0) 1 + (((7 : ℤ) : ℝ) * Dg.g f (sp 0) 2 +
      (Dg.g f (sp 1) 0 + (Dg.g f (sp 2) 0 + 0)))))) + (Dg.g f (sp 1) 2 + Dg.g f (sp 2) 1) := by
    rw [h.total, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, h.zero z0 0, h.zero z0 1, h.zero z0 2]; push_cast; ring
  constructor
  · rw [key _ (tf_Dg hT hP hQ _), sT_app, (it_dg hT X 7 0).1, (it_dg hT X 1 1).1, (it_dg hT X 1 2).1, (p_Z hT hP hQ X 7 (by decide) h0 h1).1, (p_Z hT hP hQ X 7 (by decide) h0 h2).1, (p_J hT hP hQ X (by decide) h0 h1).1, (p_J hT hP hQ X (by decide) h0 h2).1, (p_N hT hP hQ X (by decide) h).1]; rfl
  · rw [key _ (bf_Dg hT hP hQ _), sB_app, (it_dg hT X 7 0).2, (it_dg hT X 1 1).2, (it_dg hT X 1 2).2, (p_Z hT hP hQ X 7 (by decide) h0 h1).2, (p_Z hT hP hQ X 7 (by decide) h0 h2).2, (p_J hT hP hQ X (by decide) h0 h1).2, (p_J hT hP hQ X (by decide) h0 h2).2, (p_N hT hP hQ X (by decide) h).2]; rfl
/-- Entries `0, y, y`. -/
theorem pt_0yy (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) (h0 : X 0 = 0) (h2 : X 2 ≠ 0) (h : X 1 = X 2) :
    Tot T P Q X ([iD X 7 0, iD X 1 1, iD X 1 2, iZ X 14 0 2, iJ X 0 1, iJ X 0 2] ++ iE X 1 2) := by
  have z0 : rX X 0 = 0 := by unfold rX; rw [h0, Int.cast_zero]
  have e : rX X 1 = rX X 2 := by unfold rX; rw [h]
  have key (f) (h : Dg (rX X) f) : ∑ e : Fin 9 × Fin 3, f (ed e) (ed e) = ((7 : ℕ) : ℝ) * Dg.g f (sp 0) 0 + (((1 : ℕ) : ℝ) * Dg.g f (sp 1) 1 + (((1 : ℕ) : ℝ) * Dg.g f (sp 2) 2 + (((14 : ℤ) : ℝ) * Dg.g f (sp 0) 2 +
      (Dg.g f (sp 1) 0 + (Dg.g f (sp 2) 0 + 0))))) + (Dg.g f (sp 1) 2 + Dg.g f (sp 2) 1) := by
    have c := h.col_eq (d := 1) (c := 2) (by decide) e (i := 1) (by decide)
    rw [h.total, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, ← h.zero z0 1, c, h.zero z0 0, h.zero z0 2]; push_cast; ring
  constructor
  · rw [key _ (tf_Dg hT hP hQ _), sT_app, (it_dg hT X 7 0).1, (it_dg hT X 1 1).1, (it_dg hT X 1 2).1, (p_Z hT hP hQ X 14 (by decide) h0 h2).1, (p_J hT hP hQ X (by decide) h0 (h ▸ h2)).1, (p_J hT hP hQ X (by decide) h0 h2).1, (p_E hT hP hQ X (by decide) h h2).1]; rfl
  · rw [key _ (bf_Dg hT hP hQ _), sB_app, (it_dg hT X 7 0).2, (it_dg hT X 1 1).2, (it_dg hT X 1 2).2, (p_Z hT hP hQ X 14 (by decide) h0 h2).2, (p_J hT hP hQ X (by decide) h0 (h ▸ h2)).2, (p_J hT hP hQ X (by decide) h0 h2).2, (p_E hT hP hQ X (by decide) h h2).2]; rfl
/-- The total for three nonzero entries. -/
theorem key3 {X : Fin 3 → ℤ} (f) (h : Dg (rX X) f) : ∑ e : Fin 9 × Fin 3, f (ed e) (ed e) = 6 * (Dg.g f 1 0 + Dg.g f 1 1 + Dg.g f 1 2) + (((1 : ℕ) : ℝ) * Dg.g f (sp 0) 0 + (((1 : ℕ) : ℝ) * Dg.g f (sp 1) 1 + (((1 : ℕ) : ℝ) * Dg.g f (sp 2) 2 + 0))) +
    ((Dg.g f (sp 0) 1 + Dg.g f (sp 1) 0) + ((Dg.g f (sp 0) 2 + Dg.g f (sp 2) 0) + (Dg.g f (sp 1) 2 + Dg.g f (sp 2) 1))) := by
  rw [h.total, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; push_cast; ring
abbrev i3 (X : Fin 3 → ℤ) : List It := [iD X 1 0, iD X 1 1, iD X 1 2]
theorem t_i3 (hT : Maj T) (X : Fin 3 → ℤ) : ((1 : ℕ) : ℝ) * Dg.g (tf P Q (Lp (rX X))) (sp 0) 0 + (((1 : ℕ) : ℝ) * Dg.g (tf P Q (Lp (rX X))) (sp 1) 1 + (((1 : ℕ) : ℝ) * Dg.g (tf P Q (Lp (rX X))) (sp 2) 2 + 0)) = sT T P Q (Lp (rX X)) (i3 X) := by
  rw [(it_dg hT X 1 0).1, (it_dg hT X 1 1).1, (it_dg hT X 1 2).1]; rfl
theorem b_i3 (hT : Maj T) (X : Fin 3 → ℤ) : ((1 : ℕ) : ℝ) * Dg.g (bf T P Q (Lp (rX X))) (sp 0) 0 + (((1 : ℕ) : ℝ) * Dg.g (bf T P Q (Lp (rX X))) (sp 1) 1 + (((1 : ℕ) : ℝ) * Dg.g (bf T P Q (Lp (rX X))) (sp 2) 2 + 0)) = sB T P Q (Lp (rX X)) (i3 X) := by
  rw [(it_dg hT X 1 0).2, (it_dg hT X 1 1).2, (it_dg hT X 1 2).2]; rfl
/-- Three different entries. -/
theorem pt_xyz (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) (h0 : X 0 ≠ 0) (h1 : X 1 ≠ 0) (h2 : X 2 ≠ 0) (h01 : X 1 ^ 2 - X 0 ^ 2 ≠ 0) (h02 : X 2 ^ 2 - X 0 ^ 2 ≠ 0) (h12 : X 2 ^ 2 - X 1 ^ 2 ≠ 0) :
    Tot T P Q X ([iS X 6 0, iS X 6 1, iS X 6 2] ++ i3 X ++ (iN X 0 1 ++ (iN X 0 2 ++ iN X 1 2))) := by
  constructor
  · rw [key3 _ (tf_Dg hT hP hQ _), sT_app, sT_app, sT_app, sT_app, t_i3 hT, (p_N hT hP hQ X (by decide) h01).1, (p_N hT hP hQ X (by decide) h02).1, (p_N hT hP hQ X (by decide) h12).1]
    congr 2; rw [sT_cons, sT_cons, sT_cons, sT_nil]; unfold iS
    rw [← (it_tw hT hP hQ X 6 0 h0).1, ← (it_tw hT hP hQ X 6 1 h1).1, ← (it_tw hT hP hQ X 6 2 h2).1]; push_cast; ring
  · rw [key3 _ (bf_Dg hT hP hQ _), sB_app, sB_app, sB_app, sB_app, b_i3 hT, (p_N hT hP hQ X (by decide) h01).2, (p_N hT hP hQ X (by decide) h02).2, (p_N hT hP hQ X (by decide) h12).2]
    congr 2; rw [sB_cons, sB_cons, sB_cons, sB_nil]; unfold iS
    rw [← (it_tw hT hP hQ X 6 0 h0).2, ← (it_tw hT hP hQ X 6 1 h1).2, ← (it_tw hT hP hQ X 6 2 h2).2]; push_cast; ring
/-- Entries `x, x, z`. -/
theorem pt_xxz (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) (h1 : X 1 ≠ 0) (h2 : X 2 ≠ 0) (h01 : X 0 = X 1) (h02 : X 2 ^ 2 - X 0 ^ 2 ≠ 0) (h12 : X 2 ^ 2 - X 1 ^ 2 ≠ 0) :
    Tot T P Q X ([iS X 12 1, iS X 6 2] ++ i3 X ++ (iE X 0 1 ++ (iN X 0 2 ++ iN X 1 2))) := by
  have e : rX X 0 = rX X 1 := by unfold rX; rw [h01]
  constructor
  · rw [key3 _ (tf_Dg hT hP hQ _), sT_app, sT_app, sT_app, sT_app, t_i3 hT, (p_E hT hP hQ X (by decide) h01 h1).1, (p_N hT hP hQ X (by decide) h02).1, (p_N hT hP hQ X (by decide) h12).1]
    congr 2; rw [sT_cons, sT_cons, sT_nil, (tf_Dg hT hP hQ _).col_eq (by decide) e (i := 1) (by decide)]; unfold iS
    rw [← (it_tw hT hP hQ X 12 1 h1).1, ← (it_tw hT hP hQ X 6 2 h2).1]; push_cast; ring
  · rw [key3 _ (bf_Dg hT hP hQ _), sB_app, sB_app, sB_app, sB_app, b_i3 hT, (p_E hT hP hQ X (by decide) h01 h1).2, (p_N hT hP hQ X (by decide) h02).2, (p_N hT hP hQ X (by decide) h12).2]
    congr 2; rw [sB_cons, sB_cons, sB_nil, (bf_Dg hT hP hQ _).col_eq (by decide) e (i := 1) (by decide)]; unfold iS
    rw [← (it_tw hT hP hQ X 12 1 h1).2, ← (it_tw hT hP hQ X 6 2 h2).2]; push_cast; ring
/-- Entries `x, z, z`. -/
theorem pt_xzz (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) (h0 : X 0 ≠ 0) (h2 : X 2 ≠ 0) (h12 : X 1 = X 2) (h01 : X 1 ^ 2 - X 0 ^ 2 ≠ 0) (h02 : X 2 ^ 2 - X 0 ^ 2 ≠ 0) :
    Tot T P Q X ([iS X 6 0, iS X 12 2] ++ i3 X ++ (iN X 0 1 ++ (iN X 0 2 ++ iE X 1 2))) := by
  have e : rX X 1 = rX X 2 := by unfold rX; rw [h12]
  constructor
  · rw [key3 _ (tf_Dg hT hP hQ _), sT_app, sT_app, sT_app, sT_app, t_i3 hT, (p_N hT hP hQ X (by decide) h01).1, (p_N hT hP hQ X (by decide) h02).1, (p_E hT hP hQ X (by decide) h12 h2).1]
    congr 2; rw [sT_cons, sT_cons, sT_nil, (tf_Dg hT hP hQ _).col_eq (d := 1) (c := 2) (by decide) e (i := 1) (by decide)]; unfold iS
    rw [← (it_tw hT hP hQ X 6 0 h0).1, ← (it_tw hT hP hQ X 12 2 h2).1]; push_cast; ring
  · rw [key3 _ (bf_Dg hT hP hQ _), sB_app, sB_app, sB_app, sB_app, b_i3 hT, (p_N hT hP hQ X (by decide) h01).2, (p_N hT hP hQ X (by decide) h02).2, (p_E hT hP hQ X (by decide) h12 h2).2]
    congr 2; rw [sB_cons, sB_cons, sB_nil, (bf_Dg hT hP hQ _).col_eq (d := 1) (c := 2) (by decide) e (i := 1) (by decide)]; unfold iS
    rw [← (it_tw hT hP hQ X 6 0 h0).2, ← (it_tw hT hP hQ X 12 2 h2).2]; push_cast; ring
/-- Three equal entries. -/
theorem pt_xxx (hT : Maj T) (hP : Al T P) (hQ : Al T Q) (X : Fin 3 → ℤ) (h2 : X 2 ≠ 0) (h01 : X 0 = X 1) (h12 : X 1 = X 2) :
    Tot T P Q X ([iS X 18 2] ++ i3 X ++ (iE X 0 1 ++ (iE X 0 2 ++ iE X 1 2))) := by
  have e : rX X 1 = rX X 2 := by unfold rX; rw [h12]
  have e' : rX X 0 = rX X 2 := by unfold rX; rw [h01, h12]
  constructor
  · rw [key3 _ (tf_Dg hT hP hQ _), sT_app, sT_app, sT_app, sT_app, t_i3 hT, (p_E hT hP hQ X (by decide) h01 (h12 ▸ h2)).1, (p_E hT hP hQ X (by decide) (h01.trans h12) h2).1, (p_E hT hP hQ X (by decide) h12 h2).1]
    congr 2; rw [sT_cons, sT_nil, (tf_Dg hT hP hQ _).col_eq (d := 1) (c := 2) (by decide) e (i := 1) (by decide), (tf_Dg hT hP hQ _).col_eq (d := 0) (c := 2) (by decide) e' (i := 1) (by decide)]; unfold iS
    rw [← (it_tw hT hP hQ X 18 2 h2).1]; push_cast; ring
  · rw [key3 _ (bf_Dg hT hP hQ _), sB_app, sB_app, sB_app, sB_app, b_i3 hT, (p_E hT hP hQ X (by decide) h01 (h12 ▸ h2)).2, (p_E hT hP hQ X (by decide) (h01.trans h12) h2).2, (p_E hT hP hQ X (by decide) h12 h2).2]
    congr 2; rw [sB_cons, sB_nil, (bf_Dg hT hP hQ _).col_eq (d := 1) (c := 2) (by decide) e (i := 1) (by decide), (bf_Dg hT hP hQ _).col_eq (d := 0) (c := 2) (by decide) e' (i := 1) (by decide)]; unfold iS
    rw [← (it_tw hT hP hQ X 18 2 h2).2]; push_cast; ring
end Generic

#print axioms pt_001
#print axioms pt_0yz
#print axioms pt_0yy
#print axioms pt_xyz
#print axioms pt_xxz
#print axioms pt_xzz
#print axioms pt_xxx
end
end FCP.GenAct
