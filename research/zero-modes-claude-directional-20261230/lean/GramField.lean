import MatField

/-! LOCAL CANDIDATE, not qualified. The two sides of a matrix identity as fields of `MatField`.

`mat R`: `Σ q · s^a u^b v^c · (G^p)_{jk}` for a list of `((a, b, c), p, q)`, `G = xᵀx`. `cof g`: the symmetrized matrix
`Σ_i x_{ik} g(x)_{ij}` of a covector field `g` that turns with `x`. **`mat_MF`**, **`cof_MF`**. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.MatField
noncomputable section
open Finset FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.SeedMoments FCP.SectionParity FCP.CoreShape
open FCP.TriangleGauge (sp)

/-! ### The Gram matrix -/
def gr (x : Pt) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j k => dot (cl x j) (cl x k)
def Hm (m : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (hm m)
theorem Hm_sq {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) : Hm m * Hm m = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, ← hm_orth h a b]
  refine sum_congr rfl fun j _ => ?_
  change hm m a j * _ = hm m j a * _
  congr 1; unfold hm; simp only [eq_comm (a := a)]; ring
theorem ht_col (m : Fin 3 → ℝ) (x : Pt) (j : Fin 3) (i : Fin 9) : CoreShape.ht m x (i, j) = ∑ a, hm m j a * x (i, a) := by
  unfold CoreShape.ht hm
  simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [mul_sum, sum_mul]; congr 1; exact sum_congr rfl fun a _ => by ring
theorem gr_ht (m : Fin 3 → ℝ) (x : Pt) : gr (CoreShape.ht m x) = Hm m * gr x * Hm m := by
  ext j k
  rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, gr, Matrix.of_apply, dot, cl, ht_col]
  simp only [sum_mul_sum, sum_mul, mul_sum]
  rw [sum_comm]; refine Eq.trans (sum_congr rfl fun a _ => sum_comm) ?_
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  have s : hm m k b = Hm m b k := by change hm m k b = hm m b k; unfold hm; simp only [eq_comm (a := k)]; ring
  change hm m j a * x (i, a) * (hm m k b * x (i, b)) = hm m j a * (x (i, a) * x (i, b)) * Hm m b k
  rw [s]; ring
theorem ss_tr (x : Pt) : ss x = (gr x).trace := by rw [ss_eq, Matrix.trace_fin_three]; rfl
theorem uu_tr (x : Pt) : uu x = ((gr x).trace ^ 2 - (gr x * gr x).trace) / 2 := by
  rw [uu_eq, Matrix.trace_fin_three, Matrix.trace_fin_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, gr, Matrix.of_apply]
  rw [dot_comm (cl x 1) (cl x 0), dot_comm (cl x 2) (cl x 0), dot_comm (cl x 2) (cl x 1)]; ring
theorem vv_det (x : Pt) : vv x = (gr x).det := by
  rw [Matrix.det_fin_three]; unfold vv V3; simp only [gr, Matrix.of_apply]
  rw [dot_comm (cl x 1) (cl x 0), dot_comm (cl x 2) (cl x 0), dot_comm (cl x 2) (cl x 1)]; ring

theorem conj_pow {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (A : Matrix (Fin 3) (Fin 3) ℝ) : ∀ p : ℕ, (Hm m * A * Hm m) ^ p = Hm m * A ^ p * Hm m
  | 0 => by rw [pow_zero, pow_zero, mul_one, Hm_sq h]
  | p + 1 => by rw [pow_succ, conj_pow h A p, pow_succ]; simp only [mul_assoc]; rw [← mul_assoc (Hm m) (Hm m), Hm_sq h, one_mul]
theorem tr_conj {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (A : Matrix (Fin 3) (Fin 3) ℝ) : (Hm m * A * Hm m).trace = A.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Hm_sq h, one_mul]
theorem ss_ht {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Pt) : ss (CoreShape.ht m x) = ss x := by rw [ss_tr, ss_tr, gr_ht, tr_conj h]
theorem uu_ht {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Pt) : uu (CoreShape.ht m x) = uu x := by
  rw [uu_tr, uu_tr, gr_ht, tr_conj h, ← sq, conj_pow h, tr_conj h, sq (gr x)]
theorem vv_ht {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Pt) : vv (CoreShape.ht m x) = vv x := by
  rw [vv_det, vv_det, gr_ht, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Hm_sq h, Matrix.det_one, one_mul]

/-! ### Polynomial fields -/
abbrev MRow := (ℕ × ℕ × ℕ) × ℕ × ℚ
def sm (e : ℕ × ℕ × ℕ) (x : Pt) : ℝ := ss x ^ e.1 * uu x ^ e.2.1 * vv x ^ e.2.2
def mat (R : List MRow) (x : Pt) (j k : Fin 3) : ℝ := (R.map fun r => (r.2.2 : ℝ) * sm r.1 x * (gr x ^ r.2.1) j k).sum

theorem mf_zero : MF fun _ _ _ => 0 := ⟨fun _ _ => continuous_const, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun m h x j k => by simp⟩
theorem MF.add {M N : Pt → M3} (h : MF M) (h' : MF N) : MF fun x j k => M x j k + N x j k where
  cont j k := (h.cont j k).add (h'.cont j k)
  symm x j k := by rw [h.symm, h'.symm]
  row j k i i' hi t x := by have a := h.row j k i i' hi t x; have b := h'.row j k i i' hi t x; dsimp only at a b ⊢; rw [a, b]
  col m hm x j k := by rw [h.col m hm, h'.col m hm]; simp only [mul_add, sum_add_distrib]

theorem gr_row {i i' : Fin 9} (hi : i ≠ i') (t : ℝ) (x : Pt) : gr (rowRot i i' t x) = gr x := by ext j k; exact dot_row hi t x j k
theorem gr_symm (x : Pt) : (gr x).transpose = gr x := by ext j k; exact dot_comm _ _
theorem gr_cont : Continuous gr := continuous_matrix fun j k => (continuous_finsetSum univ fun i _ => (continuous_apply (i, j)).mul (continuous_apply (i, k)) : Continuous fun x : Pt => ∑ i, x (i, j) * x (i, k))
theorem pow_c : ∀ p : ℕ, Continuous fun x => gr x ^ p
  | 0 => by simp only [pow_zero]; exact continuous_const
  | p + 1 => by simp only [pow_succ]; exact (pow_c p).matrix_mul gr_cont
theorem ss_cont' : Continuous ss := continuous_finsetSum _ fun p _ => (continuous_apply p).pow 2

theorem term_MF (r : MRow) : MF fun x j k => (r.2.2 : ℝ) * sm r.1 x * (gr x ^ r.2.1) j k where
  cont j k := by
    have a := ss_cont'; have b := uu_cont; have c := vv_cont
    have d : Continuous fun x => (gr x ^ r.2.1) j k := (pow_c r.2.1).matrix_elem j k
    exact (continuous_const.mul (((a.pow _).mul (b.pow _)).mul (c.pow _))).mul d
  symm x j k := by
    have : (gr x ^ r.2.1).transpose = gr x ^ r.2.1 := by rw [Matrix.transpose_pow, gr_symm]
    conv_lhs => rw [← this]
    rfl
  row j k i i' hi t x := by dsimp only; unfold sm; rw [gr_row hi, ss_inv.row i i' hi, uu_inv.row i i' hi, vv_inv.row i i' hi]
  col m h x j k := by
    unfold sm; rw [ss_ht h, uu_ht h, vv_ht h, gr_ht, conj_pow h, Matrix.mul_apply]
    simp only [Matrix.mul_apply, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have s : hm m k b = Hm m b k := by change hm m k b = hm m b k; unfold hm; simp only [eq_comm (a := k)]; ring
    rw [s]; change _ * (hm m j a * _ * _) = _; ring
theorem mat_MF : ∀ R : List MRow, MF (mat R)
  | [] => mf_zero
  | r :: R => (term_MF r).add (mat_MF R)

/-! ### Covector fields -/
def cof (g : Pt → Pt) (x : Pt) (j k : Fin 3) : ℝ := (∑ i, x (i, k) * g x (i, j) + ∑ i, x (i, j) * g x (i, k)) / 2
/-- `Σ_e v_e g(x)_e`. -/
def pr (v w : Pt) : ℝ := ∑ e, v e * w e
/-- Column `k` of `x`, placed in column `j`. -/
def mv (x : Pt) (j k : Fin 3) : Pt := fun p => if p.2 = j then x (p.1, k) else 0
theorem pr_mv (x w : Pt) (j k : Fin 3) : pr (mv x j k) w = ∑ i, x (i, k) * w (i, j) := by
  unfold pr mv; rw [Fintype.sum_prod_type]; refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
theorem mv_row {i i' : Fin 9} (hi : i ≠ i') (t : ℝ) (x : Pt) (j k : Fin 3) : mv (rowRot i i' t x) j k = rowRot i i' t (mv x j k) := by
  funext ⟨l, a⟩
  by_cases h : l = i
  · subst h; rw [rot_i]; unfold mv; dsimp only; rw [rot_i]; split_ifs <;> ring
  · by_cases h' : l = i'
    · subst h'; rw [rot_j hi]; unfold mv; dsimp only; rw [rot_j hi]; split_ifs <;> ring
    · rw [rot_k h h']; unfold mv; dsimp only; rw [rot_k h h']
theorem mv_ht {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Pt) (j k : Fin 3) (w : Pt) :
    pr (mv (CoreShape.ht m x) j k) w = ∑ a, ∑ b, hm m j a * hm m k b * pr (CoreShape.ht m (mv x a b)) w := by
  have s (a b : Fin 3) : hm m a b = hm m b a := by unfold hm; simp only [eq_comm (a := a)]; ring
  have e (p : Fin 9 × Fin 3) : mv (CoreShape.ht m x) j k p = ∑ a, ∑ b, hm m j a * hm m k b * CoreShape.ht m (mv x a b) p := by
    obtain ⟨i, c⟩ := p
    simp only [ht_col]; unfold mv; dsimp only
    simp only [mul_ite, mul_zero, sum_ite_eq', sum_ite_eq, mem_univ, ite_true, ht_col]
    have o := hm_orth h j c
    calc (if c = j then ∑ a, hm m k a * x (i, a) else 0) = (∑ a, hm m a j * hm m a c) * ∑ b, hm m k b * x (i, b) := by
          rw [o]; simp only [ite_mul, one_mul, zero_mul, eq_comm (a := c)]
      _ = _ := by
          rw [sum_mul]; refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]; exact sum_congr rfl fun b _ => by rw [s a j, s a c]; ring
  unfold pr; simp only [e, sum_mul, mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun b _ => sum_congr rfl fun p _ => by ring

/-- `g` turns with `x`. -/
structure Co (g : Pt → Pt) : Prop where
  cont : ∀ e, Continuous fun x => g x e
  row : ∀ i : Fin 9, i ≠ 8 → ∀ t x v, pr (rowRot i 8 t v) (g (rowRot i 8 t x)) = pr v (g x)
  col : ∀ m : Fin 3 → ℝ, ∑ b, m b ^ 2 = 1 → ∀ x v, pr (CoreShape.ht m v) (g (CoreShape.ht m x)) = pr v (g x)

theorem cof_pr (g : Pt → Pt) (x : Pt) (j k : Fin 3) : cof g x j k = (pr (mv x j k) (g x) + pr (mv x k j) (g x)) / 2 := by rw [pr_mv, pr_mv]; rfl
theorem cof_MF {g : Pt → Pt} (h : Co g) : MF (cof g) where
  cont j k := by have c := h.cont; unfold cof; fun_prop
  symm x j k := by unfold cof; rw [add_comm]
  row j k := all_planes fun i hi t x => by
    rw [cof_pr, cof_pr, mv_row hi, mv_row hi, h.row i hi, h.row i hi]
  col m hm' x j k := by
    simp only [cof_pr]
    rw [mv_ht hm', mv_ht hm']
    simp only [h.col m hm']
    rw [sum_comm (f := fun a b => hm m k a * hm m j b * pr (mv x a b) (g x))]
    rw [← sum_add_distrib, sum_div]; refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun b _ => by ring

/-- The first entry at a diagonal point. -/
theorem cof_lit (g : Pt → Pt) (σ : Fin 3 → ℝ) : cof g (lit σ) 0 0 = σ 0 * g (lit σ) (8, 0) := by
  have s : ∑ i, lit σ (i, 0) * g (lit σ) (i, 0) = σ 0 * g (lit σ) (8, 0) := by
    rw [sum_eq_single (8 : Fin 9) (fun i _ hi => by unfold lit; dsimp only; rw [ite_eq_right (show ¬ i = sp 0 from hi), zero_mul]) (fun hi => absurd (mem_univ _) hi)]; rfl
  unfold cof; rw [s]; ring
theorem gr_lit (σ : Fin 3 → ℝ) : gr (lit σ) = Matrix.diagonal fun a => σ a ^ 2 := by
  ext a b; rw [Matrix.diagonal_apply]; exact dot_lit σ a b
theorem mat_lit (R : List MRow) (σ : Fin 3 → ℝ) (j : Fin 3) : mat R (lit σ) j j = (R.map fun r => (r.2.2 : ℝ) * sm r.1 (lit σ) * (σ j ^ 2) ^ r.2.1).sum := by
  unfold mat; simp only [gr_lit, Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply]

/-- **Reduction to one entry at diagonal points.** -/
theorem cof_eq {g : Pt → Pt} (h : Co g) (R : List MRow) (h0 : ∀ σ, σ 0 * g (lit σ) (8, 0) = mat R (lit σ) 0 0) (x : Pt) (j k : Fin 3) : cof g x j k = mat R x j k :=
  sub_eq_zero.mp (((cof_MF h).sub (mat_MF R)).zero (fun σ => by rw [cof_lit, h0, sub_self]) x j k)

#print axioms cof_eq
end
end FCP.MatField
