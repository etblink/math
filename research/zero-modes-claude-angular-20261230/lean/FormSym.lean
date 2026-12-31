import Forms

/-! LOCAL CANDIDATE, not qualified. The forms `t` and `b` at a diagonal point: invariance and reduction to few components.

`tf P Q x v w = Re ⟪∂_v P, ∂_w Q⟫`, `bf T P Q x v w = Re ⟪P, B_v(x) ∂_w Q⟫`. **`tf_fix`**, **`bf_fix`**: invariance under a vector field that vanishes at `x`.
For any bilinear form with these invariances (`Dg`): spare rows give equal terms (`Dg.spare`), a zero row equals a spare row (`Dg.zero`), and for two equal
entries the two mixed directions are replaced by the difference of the diagonal ones (`Dg.pair_eq`), colours can be exchanged (`Dg.col_eq`). -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FCP.GenAct
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.ReducedTrial FCP.LiteralGenerators FCP.CasimirAlgebra FCP.ColourSpin FCP.CarBilinear FCP.BFSSFixed52ChargeIBP
open FCP.TwoCol (QQ)
open FCP.LineRule (Lp)
open FCP.SeedMoments (lit)
open FCP.TriangleGauge (sp)
open FCP.GramAction (X_sym)
open scoped InnerProductSpace

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
theorem DN_add (T : Idx → V →L[ℂ] V) (N N') (w : V) : DN T (N + N') w = DN T N w + DN T N' w := by rw [DN_lin, DN_lin, DN_lin, D_add]; rfl
theorem DN_zero (T : Idx → V →L[ℂ] V) (w : V) : DN T 0 w = 0 := by rw [DN_lin, D_zero]; rfl
theorem DN_neg (T : Idx → V →L[ℂ] V) (N) (w : V) : DN T (-N) w = -DN T N w := by rw [DN_lin, DN_lin, D_neg]; rfl
theorem rp_neg_r (a b : V) : rp a (-b) = -rp a b := by rw [← neg_one_smul ℝ, rp_smul_right, neg_one_mul]
theorem rp_neg_l (a b : V) : rp (-a) b = -rp a b := by rw [ReducedTrial.rp_comm, rp_neg_r, ReducedTrial.rp_comm]
/-- The bilinear of a real skew matrix is skew. -/
theorem dn_skew {T : Idx → V →L[ℂ] V} (hT : Maj T) {N : Rm} (h : SR N) (a b : V) : rp a (DN T N b) = -rp (DN T N a) b := by
  have x := X_sym (sym_lin hT.adj) h.sk h.re a b
  unfold FCP.CasimirAlgebra.X at x
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_I, ← DN_lin, ← DN_lin] at x
  have y : ⟪DN T N a, b⟫_ℂ = -⟪a, DN T N b⟫_ℂ := by linear_combination Complex.I * x + (⟪DN T N a, b⟫_ℂ + ⟪a, DN T N b⟫_ℂ) * Complex.I_mul_I
  unfold rp; rw [y, map_neg, neg_neg]

/-- The operator of a pair of vectors. -/
def BB (T : Idx → V →L[ℂ] V) (x v : Es) (w : V) : V := DN T (KB x v) w
theorem two_dw {W : Type*} [AddCommGroup W] [Module ℂ W] {θ : Idx → Module.End ℂ W} (car : ∀ x y, θ x * θ y + θ y * θ x = if x = y then 1 else 0) (M : Rm) (w : W) :
    (2 : ℂ) • D θ M w = D θ (M - M.transpose) w + M.trace • w := by
  have h := LinearMap.congr_fun (two_D car M) w
  rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply] at h; exact h
theorem two_dv {T : Idx → V →L[ℂ] V} (hT : Maj T) (d e : Fin 9 × Fin 3) (w : V) : QQ T d e w = BB T (ed d) (ed e) w + (if d = e then (16 : ℂ) else 0) • w := by
  have h := two_dw (W := V) (θ := lin T) (car_lin hT.car) (F d e) w
  have t : (F d e).trace = if d = e then (16 : ℂ) else 0 := F_trace (θ := lin T) (car_lin hT.car) d e
  rw [t, ← DN_lin, ← DN_lin] at h
  unfold QQ BB; rw [KB_ed, ← h, DN_apply]
theorem es_sum (x : Es) : x = ∑ d, x d • (ed d : Es) := by ext i; simp [ed, Pi.single_apply, Finset.sum_apply]
theorem BB_add_left (T : Idx → V →L[ℂ] V) (x x' v : Es) (w : V) : BB T (x + x') v w = BB T x v w + BB T x' v w := by unfold BB; rw [KB_add_left, DN_add]
theorem BB_smul_left (T : Idx → V →L[ℂ] V) (r : ℝ) (x v : Es) (w : V) : BB T (r • x) v w = r • BB T x v w := by unfold BB; rw [KB_smul_left, DN_smul, Complex.coe_smul]
theorem BB_add_right (T : Idx → V →L[ℂ] V) (x v v' : Es) (w : V) : BB T x (v + v') w = BB T x v w + BB T x v' w := by unfold BB; rw [KB_add_right, DN_add]
theorem BB_smul_right (T : Idx → V →L[ℂ] V) (r : ℝ) (x v : Es) (w : V) : BB T x (r • v) w = r • BB T x v w := by unfold BB; rw [KB_smul_right, DN_smul, Complex.coe_smul]
theorem BB_zero (T : Idx → V →L[ℂ] V) (v : Es) (w : V) : BB T 0 v w = 0 := by unfold BB; rw [KB_zero_left, DN_zero]
theorem BB_sum {ι : Type*} (T : Idx → V →L[ℂ] V) (s : Finset ι) (r : ι → ℝ) (f : ι → Es) (v : Es) (w : V) : BB T (∑ i ∈ s, r i • f i) v w = ∑ i ∈ s, r i • BB T (f i) v w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, BB_zero]
  | insert a s h ih => rw [sum_insert h, sum_insert h, BB_add_left, BB_smul_left, ih]
theorem BB_self (T : Idx → V →L[ℂ] V) (v : Es) (w : V) : BB T v v w = 0 := by unfold BB KB; rw [sub_self, DN_zero]
theorem BB_skew {T : Idx → V →L[ℂ] V} (hT : Maj T) (x v : Es) (a b : V) : rp a (BB T x v b) = -rp (BB T x v a) b := dn_skew hT (KB_SR x v) a b
/-- The correction operator. -/
theorem bt_eq {κ : Type*} [Fintype κ] {T : Idx → V →L[ℂ] V} (hT : Maj T) {U : κ → (Fin 9 × Fin 3) → V →L[ℂ] V} (hU : ∀ d e w, Aop U d e w = (2 : ℂ) • Dv T (F d e) w)
    (x : Es) (e : Fin 9 × Fin 3) (w : V) : Bt U x e w = BB T x (ed e) w := by
  conv_rhs => rw [es_sum x, BB_sum]
  unfold Bt; rw [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, one_apply_eq_self]
  have t (d) : ((x d : ℂ) • Aop U d e) w = x d • BB T (ed d) (ed e) w + (if d = e then ((16 * x e : ℝ) : ℂ) • w else 0) := by
    rw [_root_.smul_apply, hU, Complex.coe_smul]
    change x d • QQ T d e w = _
    rw [two_dv hT, smul_add]; congr 1
    split_ifs with h
    · subst h; rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
    · rw [zero_smul, smul_zero]
  simp only [t, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]; abel

/-! ### Invariance -/
def tf (P Q : Es → V) (x v w : Es) : ℝ := rp (fderiv ℝ P x v) (fderiv ℝ Q x w)
def bf (T : Idx → V →L[ℂ] V) (P Q : Es → V) (x v w : Es) : ℝ := rp (P x) (BB T x v (fderiv ℝ Q x w))
theorem tf_fix {T : Idx → V →L[ℂ] V} (hT : Maj T) {P Q : Es → V} (gP : P.HasTemperateGrowth) (gQ : Q.HasTemperateGrowth) {M : Es →L[ℝ] Es} {N : Rm} (sN : SR N) (hP : Rl T P M N) (hQ : Rl T Q M N)
    {x : Es} (z : M x = 0) (v w : Es) : tf P Q x (M v) w + tf P Q x v (M w) = 0 := by
  unfold tf; rw [rl_fix gP hP z, rl_fix gQ hQ z, dn_skew hT sN]; ring
theorem bf_fix {T : Idx → V →L[ℂ] V} (hT : Maj T) {P Q : Es → V} (gQ : Q.HasTemperateGrowth) {M : Es →L[ℝ] Es} {N : Rm} (sN : SR N) (hP : Rl T P M N) (hQ : Rl T Q M N) (c : Cg M N)
    {x : Es} (z : M x = 0) (v w : Es) : bf T P Q x (M v) w + bf T P Q x v (M w) = 0 := by
  have k := DN_comm hT sN.sk (KB_SR x v).sk (fderiv ℝ Q x w)
  have k2 := c.comm sN.sk x v
  rw [z, KB_zero_left, zero_add] at k2
  rw [← DN_smul, k2] at k
  unfold bf BB
  rw [rl_fix gQ hQ z, ← k, sub_eq_add_neg, rp_add_right, rp_neg_r, dn_skew hT sN, rl_zero hP z]
  have z0 (b : V) : rp 0 b = 0 := by unfold rp; rw [inner_zero_left]; rfl
  rw [z0]; ring
theorem bf_left {T : Idx → V →L[ℂ] V} (hT : Maj T) (P Q : Es → V) (x v w : Es) : bf T P Q x v w = -rp (BB T x v (P x)) (fderiv ℝ Q x w) := BB_skew hT x v _ _

/-! ### Generators at a diagonal point -/
theorem Rl.add {T : Idx → V →L[ℂ] V} {P : Es → V} {M M' : Es →L[ℝ] Es} {N N' : Rm} (h : Rl T P M N) (h' : Rl T P M' N') : Rl T P (M + M') (N + N') := fun x => by
  rw [_root_.add_apply, map_add, h, h', DN_add]
/-- All relations of a field. -/
structure Al (T : Idx → V →L[ℂ] V) (P : Es → V) : Prop where
  gr : P.HasTemperateGrowth
  row : ∀ i j, i ≠ j → Rl T P (rowM i j) (Nr i j)
  col : ∀ c d, c ≠ d → Rl T P (colM c d) (Nc c d)

/-- A bilinear form with the invariances of a diagonal point. -/
structure Dg (σ : Fin 3 → ℝ) (f : Es → Es → ℝ) : Prop where
  al : ∀ u v w, f (u + v) w = f u w + f v w
  sl : ∀ (r : ℝ) v w, f (r • v) w = r * f v w
  ar : ∀ u v w, f u (v + w) = f u v + f u w
  sr : ∀ (r : ℝ) v w, f v (r • w) = r * f v w
  row : ∀ i j, i ≠ j → rowM i j (Lp σ) = 0 → ∀ v w, f (rowM i j v) w + f v (rowM i j w) = 0
  mix : ∀ d c, d ≠ c → (rowM (sp d) (sp c) + colM d c) (Lp σ) = 0 → ∀ v w, f ((rowM (sp d) (sp c) + colM d c) v) w + f v ((rowM (sp d) (sp c) + colM d c) w) = 0
theorem sp_ne : ∀ d c : Fin 3, d ≠ c → sp d ≠ sp c := by decide
theorem tf_Dg {T : Idx → V →L[ℂ] V} (hT : Maj T) {P Q : Es → V} (hP : Al T P) (hQ : Al T Q) (σ : Fin 3 → ℝ) : Dg σ (tf P Q (Lp σ)) where
  al u v w := by unfold tf; rw [map_add, rp_add_left]
  sl r v w := by unfold tf; rw [map_smul, rp_smul_left]
  ar u v w := by unfold tf; rw [map_add, rp_add_right]
  sr r v w := by unfold tf; rw [map_smul, rp_smul_right]
  row i j ij z := tf_fix hT hP.gr hQ.gr (Nr_SR ij) (hP.row i j ij) (hQ.row i j ij) z
  mix d c dc z := tf_fix hT hP.gr hQ.gr ((Nr_SR (sp_ne d c dc)).add (Nc_SR d c)) ((hP.row _ _ (sp_ne d c dc)).add (hP.col d c dc)) ((hQ.row _ _ (sp_ne d c dc)).add (hQ.col d c dc)) z
theorem bf_Dg {T : Idx → V →L[ℂ] V} (hT : Maj T) {P Q : Es → V} (hP : Al T P) (hQ : Al T Q) (σ : Fin 3 → ℝ) : Dg σ (bf T P Q (Lp σ)) where
  al u v w := by unfold bf; rw [BB_add_right, rp_add_right]
  sl r v w := by unfold bf; rw [BB_smul_right, rp_smul_right]
  ar u v w := by unfold bf BB; rw [map_add, map_add, rp_add_right]
  sr r v w := by unfold bf BB; rw [map_smul, ← Complex.coe_smul, map_smul, Complex.coe_smul, rp_smul_right]
  row i j ij z := bf_fix hT hQ.gr (Nr_SR ij) (hP.row i j ij) (hQ.row i j ij) (cg_row ij) z
  mix d c dc z := bf_fix hT hQ.gr ((Nr_SR (sp_ne d c dc)).add (Nc_SR d c)) ((hP.row _ _ (sp_ne d c dc)).add (hP.col d c dc)) ((hQ.row _ _ (sp_ne d c dc)).add (hQ.col d c dc)) ((cg_row (sp_ne d c dc)).add (cg_col d c)) z
end Generic

/-! ### Reductions -/
abbrev e_ (i : Fin 9) (c : Fin 3) : Es := ed (i, c)
theorem row_j {i j : Fin 9} (ij : i ≠ j) (a : Fin 3) : rowM i j (e_ j a) = e_ i a := by
  ext ⟨k, b⟩; rw [rowM_apply]; unfold rowF; dsimp only; rw [ed_ap, ed_ap, ed_ap]
  by_cases h : k = i
  · subst h; simp [ij]
  · by_cases h' : k = j <;> simp [h, h', ij, ij.symm]
theorem row_i {i j : Fin 9} (ij : i ≠ j) (a : Fin 3) : rowM i j (e_ i a) = -e_ j a := by
  ext ⟨k, b⟩; rw [rowM_apply, PiLp.neg_apply]; unfold rowF; dsimp only; rw [ed_ap, ed_ap, ed_ap]
  by_cases h : k = j
  · subst h; simp [ij.symm]
  · by_cases h' : k = i <;> simp [h, h', ij, ij.symm]
theorem row_o {i j k : Fin 9} (h : k ≠ i) (h' : k ≠ j) (a : Fin 3) : rowM i j (e_ k a) = 0 := by
  ext ⟨l, b⟩; rw [rowM_apply]; unfold rowF; dsimp only; rw [ed_ap, ed_ap]
  simp [h.symm, h'.symm]
theorem col_d {c d : Fin 3} (cd : c ≠ d) (i : Fin 9) : colM c d (e_ i d) = e_ i c := by
  ext ⟨k, b⟩; rw [colM_apply]; unfold colF; dsimp only; rw [ed_ap, ed_ap, ed_ap]
  by_cases h : b = c
  · subst h; simp [cd]
  · by_cases h' : b = d <;> simp [h, h', cd, cd.symm]
theorem col_c {c d : Fin 3} (cd : c ≠ d) (i : Fin 9) : colM c d (e_ i c) = -e_ i d := by
  ext ⟨k, b⟩; rw [colM_apply, PiLp.neg_apply]; unfold colF; dsimp only; rw [ed_ap, ed_ap, ed_ap]
  by_cases h : b = d
  · subst h; simp [cd.symm]
  · by_cases h' : b = c <;> simp [h, h', cd, cd.symm]
/-- The vector fields at the point. -/
theorem row_pt (σ : Fin 3 → ℝ) {i : Fin 9} {c : Fin 3} (hi : lit σ (i, c) = 0) (hi' : ∀ a, lit σ (i, a) = 0) : rowM i (sp c) (Lp σ) = σ c • e_ i c := by
  have inj : ∀ a b : Fin 3, sp a = sp b → a = b := by decide
  ext ⟨k, b⟩; rw [rowM_apply, PiLp.smul_apply]; unfold rowF; dsimp only; rw [ed_ap]
  change (if k = i then lit σ (sp c, b) else 0) - (if k = sp c then lit σ (i, b) else 0) = σ c * (if (k, b) = (i, c) then 1 else 0)
  rw [hi', ite_self, sub_zero]
  unfold lit; dsimp only
  by_cases h : k = i
  · subst h
    by_cases h' : b = c
    · subst h'; simp
    · rw [ite_eq_left rfl, ite_eq_right (fun e => h' (inj c b e).symm), ite_eq_right (fun e => h' (congrArg Prod.snd e)), mul_zero]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (congrArg Prod.fst e)), mul_zero]
theorem lit_sp (σ : Fin 3 → ℝ) (d a : Fin 3) : lit σ (sp d, a) = if a = d then σ d else 0 := by
  have inj : ∀ a b : Fin 3, sp a = sp b → a = b := by decide
  unfold lit; dsimp only
  by_cases h : a = d
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (fun e => h (inj d a e).symm), ite_eq_right h]
theorem rows_pt (σ : Fin 3 → ℝ) {d c : Fin 3} (dc : d ≠ c) : rowM (sp d) (sp c) (Lp σ) = σ c • e_ (sp d) c - σ d • e_ (sp c) d := by
  ext ⟨k, b⟩; rw [rowM_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]; unfold rowF; dsimp only; rw [ed_ap, ed_ap]
  change (if k = sp d then lit σ (sp c, b) else 0) - (if k = sp c then lit σ (sp d, b) else 0) = σ c * (if (k, b) = (sp d, c) then 1 else 0) - σ d * (if (k, b) = (sp c, d) then 1 else 0)
  rw [lit_sp, lit_sp]; simp only [Prod.mk.injEq]
  split_ifs <;> simp_all
theorem cols_pt (σ : Fin 3 → ℝ) {c d : Fin 3} (cd : c ≠ d) : colM c d (Lp σ) = σ d • e_ (sp d) c - σ c • e_ (sp c) d := by
  ext ⟨k, b⟩; rw [colM_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply]; unfold colF; dsimp only; rw [ed_ap, ed_ap]
  change (if b = c then lit σ (k, d) else 0) - (if b = d then lit σ (k, c) else 0) = σ d * (if (k, b) = (sp d, c) then 1 else 0) - σ c * (if (k, b) = (sp c, d) then 1 else 0)
  unfold lit; dsimp only; simp only [Prod.mk.injEq]
  split_ifs <;> simp_all
theorem rows_zero (σ : Fin 3 → ℝ) {i j : Fin 9} (hi : ∀ a, lit σ (i, a) = 0) (hj : ∀ a, lit σ (j, a) = 0) : rowM i j (Lp σ) = 0 := by
  ext ⟨k, b⟩; rw [rowM_apply]; unfold rowF; dsimp only
  change (if k = i then lit σ (j, b) else 0) - (if k = j then lit σ (i, b) else 0) = 0
  rw [hi, hj, ite_self, ite_self, sub_zero]
theorem spare_lit (σ : Fin 3 → ℝ) {i : Fin 9} (h : ∀ a, i ≠ sp a) (a : Fin 3) : lit σ (i, a) = 0 := ite_eq_right (h a)

namespace Dg
variable {σ : Fin 3 → ℝ} {f : Es → Es → ℝ} (h : Dg σ f)
/-- The diagonal entry of a direction. -/
def g (f : Es → Es → ℝ) (i : Fin 9) (c : Fin 3) : ℝ := f (e_ i c) (e_ i c)
include h
theorem nl (v w) : f (-v) w = -f v w := by rw [← neg_one_smul ℝ, h.sl, neg_one_mul]
theorem nr (v w) : f v (-w) = -f v w := by rw [← neg_one_smul ℝ, h.sr, neg_one_mul]
/-- Two zero rows. -/
theorem rows {i j : Fin 9} (ij : i ≠ j) (hi : ∀ a, lit σ (i, a) = 0) (hj : ∀ a, lit σ (j, a) = 0) (c : Fin 3) : g f i c = g f j c := by
  have k := h.row i j ij (rows_zero σ hi hj) (e_ j c) (e_ i c)
  rw [row_j ij, row_i ij, h.nr] at k; unfold g; linarith
theorem mix_zero {d c : Fin 3} (dc : d ≠ c) (e : σ d = σ c) : (rowM (sp d) (sp c) + colM d c) (Lp σ) = 0 := by
  rw [_root_.add_apply, rows_pt σ dc, cols_pt σ dc, e]; abel
/-- Two equal entries: spare rows. -/
theorem col_eq {d c : Fin 3} (dc : d ≠ c) (e : σ d = σ c) {i : Fin 9} (hi : ∀ a, i ≠ sp a) : g f i d = g f i c := by
  have k := h.mix d c dc (h.mix_zero dc e) (e_ i c) (e_ i d)
  rw [_root_.add_apply, _root_.add_apply, row_o (hi d) (hi c), row_o (hi d) (hi c), col_d dc, col_c dc, zero_add, zero_add, h.nr] at k; unfold g; linarith
/-- Two equal entries: the mixed directions. -/
theorem pair_eq {d c : Fin 3} (dc : d ≠ c) (e : σ d = σ c) : g f (sp d) c + g f (sp c) d =
    (1 / 2) * (f (e_ (sp c) c - e_ (sp d) d) (e_ (sp c) c - e_ (sp d) d) + f (e_ (sp d) c - e_ (sp c) d) (e_ (sp d) c - e_ (sp c) d)) := by
  have s := sp_ne d c dc
  have k := h.mix d c dc (h.mix_zero dc e) (e_ (sp c) c - e_ (sp d) d) (e_ (sp d) c + e_ (sp c) d)
  have m1 : (rowM (sp d) (sp c) + colM d c) (e_ (sp c) c - e_ (sp d) d) = (2 : ℝ) • (e_ (sp d) c + e_ (sp c) d) := by
    rw [map_sub, _root_.add_apply, _root_.add_apply, row_j s, row_i s, col_d dc, col_c dc, two_smul]; abel
  have m2 : (rowM (sp d) (sp c) + colM d c) (e_ (sp d) c + e_ (sp c) d) = (-2 : ℝ) • (e_ (sp c) c - e_ (sp d) d) := by
    rw [map_add, _root_.add_apply, _root_.add_apply, row_j s, row_i s, col_d dc, col_c dc, neg_smul, two_smul]; abel
  rw [m1, m2, h.sl, h.sr] at k
  unfold g
  simp only [sub_eq_add_neg, h.al, h.ar, h.nl, h.nr] at k ⊢; linarith
/-- **Total over all directions.** -/
theorem total : ∑ e : Fin 9 × Fin 3, f (ed e) (ed e) = ∑ c, (6 * g f 1 c + ∑ a, g f (sp a) c) := by
  have n : ∀ i : Fin 9, i ≠ 1 → i ≠ 0 → i ≠ 7 → i ≠ 8 → ∀ c, g f i c = g f 1 c := fun i h1 h0 h7 h8 c =>
    h.rows h1 (spare_lit σ ((by decide : ∀ i : Fin 9, i ≠ 0 → i ≠ 7 → i ≠ 8 → ∀ a, i ≠ sp a) i h0 h7 h8)) (spare_lit σ (by decide)) c
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun c _ => ?_
  change ∑ i : Fin 9, g f i c = _
  rw [Fin.sum_univ_three]
  change _ = 6 * g f 1 c + (g f 8 c + g f 7 c + g f 0 c)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change g f 0 c + (g f 1 c + (g f 2 c + (g f 3 c + (g f 4 c + (g f 5 c + (g f 6 c + (g f 7 c + (g f 8 c + 0)))))))) = _
  rw [n 2 (by decide) (by decide) (by decide) (by decide), n 3 (by decide) (by decide) (by decide) (by decide), n 4 (by decide) (by decide) (by decide) (by decide),
    n 5 (by decide) (by decide) (by decide) (by decide), n 6 (by decide) (by decide) (by decide) (by decide)]; ring
/-- A zero entry: its row is like a spare row. -/
theorem zero {a : Fin 3} (z : σ a = 0) (c : Fin 3) : g f 1 c = g f (sp a) c :=
  h.rows ((by decide : ∀ a, (1 : Fin 9) ≠ sp a) a) (spare_lit σ (by decide)) (fun b => by rw [lit_sp, z, ite_self]) c
end Dg

#print axioms bt_eq
#print axioms tf_Dg
#print axioms bf_Dg
#print axioms Dg.pair_eq
#print axioms Dg.total
end
end FCP.GenAct
