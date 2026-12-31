import GenAct
import TwoCol

/-! LOCAL CANDIDATE, not qualified. The two bilinear forms of a pair of covariant fields at a fixed point, and their symmetries.

`Vm x` (48 × 16): `F d e` is a product of two such matrices (`Fb_eq`). `Cg M N`: the matrix `N` turns `Vm` with the vector field `M`, up to an even
spin factor; this holds for all row planes and colour planes (`cg_row`, `cg_col`) and for sums.
`tf`, `bf`: the forms `Re ⟪∂_v P, ∂_w Q⟫` and `Re ⟪P, B_v ∂_w Q⟫`. **`tf_fix`**, **`bf_fix`**: where the vector field vanishes both forms are invariant:
`t(Mv, w) + t(v, Mw) = 0`, and the same for `b`. **`bf_left`**: `b(v, w) = -Re ⟪B_v P, ∂_w Q⟫`. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.GenAct
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.ReducedTrial FCP.LiteralGenerators FCP.CasimirAlgebra FCP.ColourSpin FCP.CarBilinear FCP.BFSSFixed52ChargeIBP
open FCP.TwoCol (QQ)
open FCP.GramAction (G_real one_real X_sym)
open scoped InnerProductSpace

abbrev Rm := Matrix Idx Idx ℂ
/-- Skew and real. -/
structure SR (N : Rm) : Prop where
  sk : N.transpose = -N
  re : ∀ x y, (starRingEnd ℂ) (N x y) = N x y
theorem SR.add {N N' : Rm} (h : SR N) (h' : SR N') : SR (N + N') := ⟨by rw [Matrix.transpose_add, h.sk, h'.sk, neg_add], fun x y => by rw [Matrix.add_apply, map_add, h.re, h'.re]⟩
theorem SR.neg {N : Rm} (h : SR N) : SR (-N) := ⟨by rw [Matrix.transpose_neg, h.sk], fun x y => by rw [Matrix.neg_apply, map_neg, h.re]⟩

/-! ### The matrix of a vector -/
def Vm (x : Es) : Matrix Idx (Fin 16) ℂ := fun p t => ∑ i, (x (i, p.2) : ℂ) * G i p.1 t
theorem Vm_add (x y : Es) : Vm (x + y) = Vm x + Vm y := by
  ext p t; rw [Matrix.add_apply]; unfold Vm; rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [PiLp.add_apply, Complex.ofReal_add, add_mul]
theorem Vm_smul (r : ℝ) (y : Es) : Vm (r • y) = (r : ℂ) • Vm y := by
  ext p t; rw [Matrix.smul_apply]; unfold Vm; rw [smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
/-- The skew product. -/
def KB (x y : Es) : Rm := Vm x * (Vm y).transpose - Vm y * (Vm x).transpose
theorem G_sym' (i : Fin 9) (a b) : G i a b = G i b a := congrFun (congrFun (G_symm i) b) a
theorem Vm_real (x : Es) (p t) : (starRingEnd ℂ) (Vm x p t) = Vm x p t := by
  unfold Vm; rw [map_sum]; exact sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_ofReal, G_real]
theorem KB_SR (x y : Es) : SR (KB x y) where
  sk := by unfold KB; rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, neg_sub]
  re p q := by
    unfold KB; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, map_sub, map_sum, map_mul, Vm_real]
theorem ed_ap (d e : Fin 9 × Fin 3) : (ed d : Es) e = if e = d then 1 else 0 := by unfold ed; exact PiLp.single_apply 2 ℝ d 1 e
theorem Vm_ed (d : Fin 9 × Fin 3) (p t) : Vm (ed d) p t = if d.2 = p.2 then G d.1 p.1 t else 0 := by
  unfold Vm; simp only [ed_ap]
  rw [sum_eq_single d.1]
  · by_cases h : d.2 = p.2
    · rw [ite_eq_left h, ite_eq_left (by rw [← h]), Complex.ofReal_one, one_mul]
    · rw [ite_eq_right h, ite_eq_right (fun k => h (by rw [← k])), Complex.ofReal_zero, zero_mul]
  · intro i _ hi; rw [ite_eq_right (fun k => hi (by rw [← k])), Complex.ofReal_zero, zero_mul]
  · exact fun h => absurd (mem_univ _) h
theorem Fb_eq (d e : Fin 9 × Fin 3) : Vm (ed d) * (Vm (ed e)).transpose = F d e := by
  ext x y; rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, Vm_ed]
  change _ = (G d.1 * G e.1) x.1 y.1 * u d.2 e.2 x.2 y.2
  rw [Matrix.mul_apply, sum_mul]; refine sum_congr rfl fun t _ => ?_
  rw [G_sym' e.1 y.1 t]; unfold u
  by_cases h : d.2 = x.2 <;> by_cases h' : e.2 = y.2 <;> simp [h, h']
theorem F_T (d e : Fin 9 × Fin 3) : (F d e).transpose = F e d := by rw [← Fb_eq, ← Fb_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
theorem KB_ed (d e : Fin 9 × Fin 3) : KB (ed d) (ed e) = F d e - (F d e).transpose := by unfold KB; rw [Fb_eq, Fb_eq, F_T]
theorem KB_add_left (x x' y : Es) : KB (x + x') y = KB x y + KB x' y := by unfold KB; rw [Vm_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
theorem KB_smul_left (r : ℝ) (x y : Es) : KB (r • x) y = (r : ℂ) • KB x y := by unfold KB; rw [Vm_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
theorem KB_swap (x y : Es) : KB y x = -KB x y := by unfold KB; rw [neg_sub]
theorem KB_add_right (x y y' : Es) : KB x (y + y') = KB x y + KB x y' := by rw [KB_swap, KB_add_left, neg_add, ← KB_swap, ← KB_swap]
theorem KB_smul_right (r : ℝ) (x y : Es) : KB x (r • y) = (r : ℂ) • KB x y := by rw [KB_swap, KB_smul_left, ← smul_neg, ← KB_swap]
theorem KB_zero_left (y : Es) : KB 0 y = 0 := by rw [← zero_smul ℝ (0 : Es), KB_smul_left, Complex.ofReal_zero, zero_smul]

/-! ### Vector fields and matrices -/
def Cg (M : Es →L[ℝ] Es) (N : Rm) : Prop := ∃ n : Matrix (Fin 16) (Fin 16) ℂ, n.transpose = -n ∧ ∀ x, (2 : ℂ) • (N * Vm x) = Vm (M x) + Vm x * n
theorem Cg.add {M M' : Es →L[ℝ] Es} {N N' : Rm} (h : Cg M N) (h' : Cg M' N') : Cg (M + M') (N + N') := by
  obtain ⟨n, a, b⟩ := h; obtain ⟨n', a', b'⟩ := h'
  refine ⟨n + n', by rw [Matrix.transpose_add, a, a', neg_add], fun x => ?_⟩
  rw [_root_.add_apply, Vm_add, Matrix.add_mul, smul_add, b, b', Matrix.mul_add]; abel
theorem Cg.comm {M : Es →L[ℝ] Es} {N : Rm} (h : Cg M N) (hN : N.transpose = -N) (x y : Es) : (2 : ℂ) • (N * KB x y - KB x y * N) = KB (M x) y + KB x (M y) := by
  obtain ⟨n, sn, b⟩ := h
  have t (y) : (2 : ℂ) • ((Vm y).transpose * N) = -(Vm (M y)).transpose + n * (Vm y).transpose := by
    have := congrArg Matrix.transpose (b y)
    rw [Matrix.transpose_smul, Matrix.transpose_mul, hN, Matrix.transpose_add, Matrix.transpose_mul, sn, Matrix.mul_neg, Matrix.neg_mul, smul_neg] at this
    rw [neg_eq_iff_eq_neg] at this; rw [this]; abel
  have p (x y) : (2 : ℂ) • (N * (Vm x * (Vm y).transpose) - Vm x * (Vm y).transpose * N) = Vm (M x) * (Vm y).transpose + Vm x * (Vm (M y)).transpose := by
    rw [smul_sub, ← Matrix.mul_assoc, ← Matrix.smul_mul, b, Matrix.mul_assoc, ← Matrix.mul_smul, t, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]; abel
  unfold KB
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm, smul_sub, p, p]; abel
theorem G3 (i j k : Fin 9) : G i * G j * G k - G k * (G i * G j) = (if j = k then (2 : ℂ) else 0) • G i - (if i = k then (2 : ℂ) else 0) • G j := by
  have a (i k : Fin 9) : G i * G k = (if i = k then (2 : ℂ) else 0) • (1 : Matrix (Fin 16) (Fin 16) ℂ) - G k * G i := by
    by_cases h : i = k
    · subst h; rw [ite_eq_left rfl, G_sq, two_smul]; abel
    · rw [ite_eq_right h, zero_smul, zero_sub, G_anti h]
  rw [Matrix.mul_assoc, a j k, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, a i k, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
theorem cg_row {i j : Fin 9} (ij : i ≠ j) : Cg (rowM i j) (Nr i j) := by
  refine ⟨(1 / 2 : ℂ) • (G i * G j), by rw [Matrix.transpose_smul, Matrix.transpose_mul, G_symm, G_symm, G_anti ij, smul_neg, neg_neg], fun x => ?_⟩
  ext p t
  have l : ((2 : ℂ) • (Nr i j * Vm x)) p t = (1 / 2 : ℂ) * ∑ k, (x (k, p.2) : ℂ) * (G i * G j * G k) p.1 t := by
    unfold Nr Ms; rw [Matrix.smul_mul, smul_smul, Matrix.smul_apply, smul_eq_mul]
    rw [show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num]; congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    unfold Vm; simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, mul_sum]; exact sum_congr rfl fun s _ => by ring
  have r : (Vm x * ((1 / 2 : ℂ) • (G i * G j))) p t = (1 / 2 : ℂ) * ∑ k, (x (k, p.2) : ℂ) * (G k * (G i * G j)) p.1 t := by
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; congr 1
    rw [Matrix.mul_apply]; unfold Vm; simp only [sum_mul]; rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, mul_sum]; exact sum_congr rfl fun s _ => by ring
  have g (k : Fin 9) := congrFun (congrFun (G3 i j k) p.1) t
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at g
  rw [Matrix.add_apply, l, r, ← sub_eq_iff_eq_add, ← mul_sub, ← sum_sub_distrib]; simp only [← mul_sub, g]
  have v : Vm (rowM i j x) p t = (x (j, p.2) : ℂ) * G i p.1 t - (x (i, p.2) : ℂ) * G j p.1 t := by
    unfold Vm; simp only [rowM_apply]; unfold rowF; dsimp only
    push_cast; simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, apply_ite Complex.ofReal, Complex.ofReal_zero]
  rw [v]
  simp only [mul_sub, sum_sub_distrib, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_eq, mem_univ, ite_true]; ring
theorem cg_col (c d : Fin 3) : Cg (colM c d) (Nc c d) := by
  refine ⟨0, by simp, fun x => ?_⟩
  rw [Matrix.mul_zero, add_zero]
  ext p t
  have w (c d : Fin 3) : ((1 : Matrix (Fin 16) (Fin 16) ℂ).kronecker (u c d) * Vm x) p t = if p.2 = c then Vm x (p.1, d) t else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single p.1, sum_eq_single d]
    · change (1 : Matrix (Fin 16) (Fin 16) ℂ) p.1 p.1 * u c d p.2 d * _ = _
      rw [Matrix.one_apply_eq, one_mul]; unfold u
      by_cases h : p.2 = c
      · rw [ite_eq_left h, ite_eq_left ⟨h.symm, rfl⟩, one_mul]
      · rw [ite_eq_right h, ite_eq_right (fun k => h k.1.symm), zero_mul]
    · intro b _ hb
      change (1 : Matrix (Fin 16) (Fin 16) ℂ) p.1 p.1 * u c d p.2 b * _ = _
      unfold u; rw [ite_eq_right (fun k => hb k.2.symm), mul_zero, zero_mul]
    · exact fun h => absurd (mem_univ _) h
    · intro s _ hs; refine sum_eq_zero fun b _ => ?_
      change (1 : Matrix (Fin 16) (Fin 16) ℂ) p.1 s * u c d p.2 b * _ = _
      rw [Matrix.one_apply_ne hs.symm, zero_mul, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  have s : Nc c d = (1 / 2 : ℂ) • ((1 : Matrix (Fin 16) (Fin 16) ℂ).kronecker (u c d) - (1 : Matrix (Fin 16) (Fin 16) ℂ).kronecker (u d c)) := by
    unfold Nc; congr 1; ext a b; exact mul_sub _ _ _
  rw [s, Matrix.smul_mul, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, Matrix.sub_mul, Matrix.sub_apply, w, w]
  unfold Vm; simp only [colM_apply]; unfold colF; dsimp only
  simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  refine congrArg₂ _ ?_ ?_ <;> split_ifs <;> simp
theorem Nr_SR {i j : Fin 9} (h : i ≠ j) : SR (Nr i j) := ⟨Nr_skew h, fun x y => by
  unfold Nr Ms; simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply, smul_eq_mul, map_mul, map_sum, G_real, one_real]
  rw [map_div₀, map_one, map_ofNat]⟩
theorem u_ap (c d a b : Fin 3) : u c d a b = if c = a ∧ d = b then 1 else 0 := rfl
theorem u_real (c d a b : Fin 3) : (starRingEnd ℂ) (u c d a b) = u c d a b := by rw [u_ap]; split_ifs <;> simp
theorem Nc_SR (c d : Fin 3) : SR (Nc c d) := ⟨Nc_skew c d, fun x y => by
  unfold Nc; simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, smul_eq_mul, map_mul, map_sub, one_real, u_real]
  rw [map_div₀, map_one, map_ofNat]⟩

#print axioms Cg.comm
#print axioms cg_row
#print axioms cg_col
end
end FCP.GenAct
