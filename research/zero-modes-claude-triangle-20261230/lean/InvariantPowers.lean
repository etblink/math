import FieldPackage

/-! LOCAL CANDIDATE, not qualified. Invariant moments of every degree.

`Fd T x = Σ_p x_p K_p` for 48 Majorana operators `T` on any complex inner product space, `v` killed by all
rotation and colour generators, `mom m n x = Re ⟪(Fd x)^m v, (Fd x)^n v⟫`.
* `mom_inv`, `mom_cont`: `mom m n` is continuous and invariant under every plane rotation of rows and columns;
* `invariant_form`: a continuous invariant function that is a homogeneous polynomial of degree `N` on
  diagonal points is zero for odd `N`; for `N = 2q` it is a combination of `s^a u^b v^c`, `a + 2b + 3c = q`;
* `mom_odd`, `mom_even`: the two cases for `mom m n`.
No finite evaluation is used. `s, u, v` are the elementary symmetric functions of the Gram matrix of the columns. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.InvariantPowers
noncomputable section
open Finset FCP.DiagonalForm FCP.QuarticForm FCP.GramAction FCP.ColourSpin FCP.CasimirAlgebra FCP.LiteralGenerators FCP.FieldPackage FCP.ReducedTrial
open scoped InnerProductSpace

/-! ### The third scalar -/
def V3 (a b c d e f : ℝ) : ℝ := a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2
/-- Determinant of the Gram matrix of the three columns. -/
def vv (x : Pt) : ℝ := V3 (dot (cl x 0) (cl x 0)) (dot (cl x 1) (cl x 1)) (dot (cl x 2) (cl x 2)) (dot (cl x 0) (cl x 1)) (dot (cl x 0) (cl x 2)) (dot (cl x 1) (cl x 2))

theorem vv_inv : Inv vv where
  row i j h t x := by unfold vv; simp only [dot_row h]
  col b c h t x := by
    have k := Real.cos_sq_add_sin_sq t
    have d : ∀ b c : Fin 3, b ≠ c → ∃ d, d ≠ b ∧ d ≠ c ∧ ∀ y : Pt, vv y =
        V3 (dot (cl y b) (cl y b)) (dot (cl y c) (cl y c)) (dot (cl y d) (cl y d)) (dot (cl y b) (cl y c)) (dot (cl y b) (cl y d)) (dot (cl y c) (cl y d)) := by
      have s (y : Pt) : dot (cl y 1) (cl y 0) = dot (cl y 0) (cl y 1) ∧ dot (cl y 2) (cl y 0) = dot (cl y 0) (cl y 2) ∧ dot (cl y 2) (cl y 1) = dot (cl y 1) (cl y 2) :=
        ⟨dot_comm _ _, dot_comm _ _, dot_comm _ _⟩
      intro b c h
      fin_cases b <;> fin_cases c <;> first | exact absurd rfl h | skip
      · exact ⟨2, by decide, by decide, fun y => rfl⟩
      · exact ⟨1, by decide, by decide, fun y => by simp only [Fin.zero_eta, Fin.reduceFinMk]; rw [(s y).2.2]; unfold vv V3; ring⟩
      · exact ⟨2, by decide, by decide, fun y => by simp only [Fin.zero_eta, Fin.mk_one]; rw [(s y).1]; unfold vv V3; ring⟩
      · exact ⟨0, by decide, by decide, fun y => by simp only [Fin.mk_one, Fin.reduceFinMk]; rw [(s y).1, (s y).2.1]; unfold vv V3; ring⟩
      · exact ⟨1, by decide, by decide, fun y => by simp only [Fin.zero_eta, Fin.reduceFinMk]; rw [(s y).2.1, (s y).2.2]; unfold vv V3; ring⟩
      · exact ⟨0, by decide, by decide, fun y => by simp only [Fin.mk_one, Fin.reduceFinMk]; rw [(s y).1, (s y).2.1, (s y).2.2]; unfold vv V3; ring⟩
    obtain ⟨d, h1, h2, hF⟩ := d b c h
    rw [hF, hF]
    simp only [col_b, col_c h, col_d h1 h2, dot_lin, dot_lin', dot_comm (cl x c) (cl x b)]
    generalize dot (cl x b) (cl x b) = p; generalize dot (cl x c) (cl x c) = q; generalize dot (cl x d) (cl x d) = r
    generalize dot (cl x b) (cl x c) = l; generalize dot (cl x b) (cl x d) = m; generalize dot (cl x c) (cl x d) = n
    unfold V3
    linear_combination ((Real.cos t ^ 2 + Real.sin t ^ 2 + 1) * (p * q * r + 2 * l * m * n - p * n ^ 2 - q * m ^ 2 - r * l ^ 2)) * k

theorem vv_cont : Continuous vv := by unfold vv V3 dot cl; fun_prop
theorem vv_dg (σ) : vv (dg σ) = σ 0 ^ 2 * σ 1 ^ 2 * σ 2 ^ 2 := by
  unfold vv V3; simp only [dg_col, ite_true, show ((0 : Fin 3) = 1) = False by simp, show ((0 : Fin 3) = 2) = False by simp,
    show ((1 : Fin 3) = 2) = False by simp, ite_false]; ring

/-- A common diagonal representative for `f` and the three scalars. -/
theorem diagonal₃ {f : Pt → ℝ} (cf : Continuous f) (hf : Inv f) (x : Pt) : ∃ σ, f (dg σ) = f x ∧ ss (dg σ) = ss x ∧ uu (dg σ) = uu x ∧ vv (dg σ) = vv x := by
  let g : Pt → ℝ := fun y => (uu y - uu x) ^ 2 + (vv y - vv x) ^ 2
  have cu := uu_cont
  have cv := vv_cont
  have cg : Continuous g := by fun_prop
  have hg : Inv g := ⟨fun i j h t y => by change (_ - _) ^ 2 + (_ - _) ^ 2 = _; rw [uu_inv.row i j h, vv_inv.row i j h],
    fun b c h t y => by change (_ - _) ^ 2 + (_ - _) ^ 2 = _; rw [uu_inv.col b c h, vv_inv.col b c h]⟩
  obtain ⟨σ, h1, h2, h3⟩ := diagonal cf cg hf hg ss_inv x
  have h2' : (uu (dg σ) - uu x) ^ 2 + (vv (dg σ) - vv x) ^ 2 = 0 := h2.trans (by change (_ - _) ^ 2 + (_ - _) ^ 2 = (0 : ℝ); ring)
  refine ⟨σ, h1, h3, ?_, ?_⟩ <;> nlinarith [sq_nonneg (uu (dg σ) - uu x), sq_nonneg (vv (dg σ) - vv x)]

/-! ### Even symmetric polynomials in three variables -/
abbrev Fn := (Fin 3 → ℝ) → ℝ

def e₁ : Fn := fun σ => σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2
def e₂ : Fn := fun σ => σ 0 ^ 2 * σ 1 ^ 2 + σ 0 ^ 2 * σ 2 ^ 2 + σ 1 ^ 2 * σ 2 ^ 2
def e₃ : Fn := fun σ => σ 0 ^ 2 * σ 1 ^ 2 * σ 2 ^ 2
def bas (t : ℕ × ℕ × ℕ) : Fn := e₁ ^ t.1 * e₂ ^ t.2.1 * e₃ ^ t.2.2
/-- Exponents of weight `q`. -/
def idx (q : ℕ) : Finset (ℕ × ℕ × ℕ) := (range (q + 1) ×ˢ (range (q + 1) ×ˢ range (q + 1))).filter fun t => t.1 + 2 * t.2.1 + 3 * t.2.2 = q
theorem mem_idx {q : ℕ} {t : ℕ × ℕ × ℕ} : t ∈ idx q ↔ t.1 + 2 * t.2.1 + 3 * t.2.2 = q := by
  unfold idx; rw [mem_filter, mem_product, mem_product, mem_range, mem_range, mem_range]; constructor
  · exact fun h => h.2
  · exact fun h => ⟨⟨by omega, by omega, by omega⟩, h⟩
def SP (q : ℕ) : Submodule ℝ Fn := Submodule.span ℝ (bas '' (idx q : Set (ℕ × ℕ × ℕ)))

theorem bas_mem {q : ℕ} (t : ℕ × ℕ × ℕ) (h : t.1 + 2 * t.2.1 + 3 * t.2.2 = q) : bas t ∈ SP q :=
  Submodule.subset_span ⟨t, mem_idx.mpr h, rfl⟩
theorem SP_mul {q r : ℕ} {f g : Fn} (hf : f ∈ SP q) (hg : g ∈ SP r) : f * g ∈ SP (q + r) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold SP at h; rw [Submodule.span_mul_span] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨_, ⟨t, ht, rfl⟩, _, ⟨t', ht', rfl⟩, rfl⟩
  have a := mem_idx.mp ht
  have b := mem_idx.mp ht'
  have : bas t * bas t' = bas (t.1 + t'.1, t.2.1 + t'.2.1, t.2.2 + t'.2.2) := by unfold bas; simp only [pow_add]; ring
  change bas t * bas t' ∈ SP (q + r)
  rw [this]; exact bas_mem _ (by dsimp only; omega)

/-- Power sums of the squares. -/
def ps (n : ℕ) : Fn := fun σ => (σ 0 ^ 2) ^ n + (σ 1 ^ 2) ^ n + (σ 2 ^ 2) ^ n
theorem e1_mem : e₁ ∈ SP 1 := by have := bas_mem (q := 1) (1, 0, 0) rfl; simpa [bas] using this
theorem e2_mem : e₂ ∈ SP 2 := by have := bas_mem (q := 2) (0, 1, 0) rfl; simpa [bas] using this
theorem e3_mem : e₃ ∈ SP 3 := by have := bas_mem (q := 3) (0, 0, 1) rfl; simpa [bas] using this
theorem SP_congr {q : ℕ} {f g : Fn} (hf : f ∈ SP q) (h : ∀ σ, g σ = f σ) : g ∈ SP q := by rwa [show g = f from funext h]
theorem ps_zero : ps 0 ∈ SP 0 :=
  SP_congr ((SP 0).smul_mem (3 : ℝ) (bas_mem (q := 0) (0, 0, 0) rfl)) fun σ => by
    simp only [ps, bas, pow_zero, Pi.smul_apply, Pi.mul_apply, Pi.one_apply, smul_eq_mul]; norm_num
theorem ps_one : ps 1 ∈ SP 1 := SP_congr e1_mem fun σ => by simp only [ps, e₁, pow_one]
theorem ps_two : ps 2 ∈ SP 2 := by
  have k := SP_mul e1_mem e1_mem
  rw [show 1 + 1 = 2 from rfl] at k
  refine SP_congr ((SP 2).sub_mem k ((SP 2).smul_mem (2 : ℝ) e2_mem)) fun σ => ?_
  simp only [ps, e₁, e₂, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem ps_step {n : ℕ} (h0 : ps n ∈ SP n) (h1 : ps (n + 1) ∈ SP (n + 1)) (h2 : ps (n + 2) ∈ SP (n + 2)) : ps (n + 3) ∈ SP (n + 3) := by
  have k2 := SP_mul e1_mem h2
  have k1 := SP_mul e2_mem h1
  have k0 := SP_mul e3_mem h0
  rw [show 1 + (n + 2) = n + 3 by ring] at k2; rw [show 2 + (n + 1) = n + 3 by ring] at k1; rw [show 3 + n = n + 3 by ring] at k0
  refine SP_congr ((SP (n + 3)).add_mem ((SP (n + 3)).sub_mem k2 k1) k0) fun σ => ?_
  simp only [ps, e₁, e₂, e₃, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  generalize σ 0 ^ 2 = a; generalize σ 1 ^ 2 = b; generalize σ 2 ^ 2 = c
  ring
theorem ps_three (n : ℕ) : ps n ∈ SP n ∧ ps (n + 1) ∈ SP (n + 1) ∧ ps (n + 2) ∈ SP (n + 2) := by
  induction n with
  | zero => exact ⟨ps_zero, ps_one, ps_two⟩
  | succ n ih => exact ⟨ih.2.1, ih.2.2, ps_step ih.1 ih.2.1 ih.2.2⟩
theorem ps_mem (n : ℕ) : ps n ∈ SP n := (ps_three n).1

/-- Six permutations of a monomial in the squares. -/
def six (i j k : ℕ) : Fn := fun σ => (σ 0 ^ 2) ^ i * (σ 1 ^ 2) ^ j * (σ 2 ^ 2) ^ k + (σ 1 ^ 2) ^ i * (σ 0 ^ 2) ^ j * (σ 2 ^ 2) ^ k +
  (σ 0 ^ 2) ^ i * (σ 2 ^ 2) ^ j * (σ 1 ^ 2) ^ k + (σ 2 ^ 2) ^ i * (σ 1 ^ 2) ^ j * (σ 0 ^ 2) ^ k +
  (σ 1 ^ 2) ^ i * (σ 2 ^ 2) ^ j * (σ 0 ^ 2) ^ k + (σ 2 ^ 2) ^ i * (σ 0 ^ 2) ^ j * (σ 1 ^ 2) ^ k
theorem six_mem (i j k : ℕ) : six i j k ∈ SP (i + j + k) := by
  have a := SP_mul (SP_mul (ps_mem i) (ps_mem j)) (ps_mem k)
  have b := SP_mul (ps_mem (i + j)) (ps_mem k)
  have c := SP_mul (ps_mem (i + k)) (ps_mem j)
  have d := SP_mul (ps_mem (j + k)) (ps_mem i)
  rw [show i + k + j = i + j + k by ring] at c; rw [show j + k + i = i + j + k by ring] at d
  have := (SP (i + j + k)).add_mem ((SP (i + j + k)).sub_mem ((SP (i + j + k)).sub_mem ((SP (i + j + k)).sub_mem a b) c) d) ((SP (i + j + k)).smul_mem (2 : ℝ) (ps_mem (i + j + k)))
  refine SP_congr this fun σ => ?_
  simp only [six, ps, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_add]
  generalize (σ 0 ^ 2) ^ i = a; generalize (σ 1 ^ 2) ^ i = b; generalize (σ 2 ^ 2) ^ i = c
  generalize (σ 0 ^ 2) ^ j = a'; generalize (σ 1 ^ 2) ^ j = b'; generalize (σ 2 ^ 2) ^ j = c'
  generalize (σ 0 ^ 2) ^ k = d; generalize (σ 1 ^ 2) ^ k = e; generalize (σ 2 ^ 2) ^ k = f
  ring

/-- Monomials of degree `N`. -/
def mn (t : ℕ × ℕ × ℕ) : Fn := fun σ => σ 0 ^ t.1 * σ 1 ^ t.2.1 * σ 2 ^ t.2.2
def Mon (N : ℕ) : Submodule ℝ Fn := Submodule.span ℝ {f | ∃ t : ℕ × ℕ × ℕ, t.1 + t.2.1 + t.2.2 = N ∧ f = mn t}

/-- Average over the eight signs and the six permutations, linear in `f`. -/
def sgns (f : Fn) : Fn := fun σ => f ![σ 0, σ 1, σ 2] + f ![-σ 0, σ 1, σ 2] + f ![σ 0, -σ 1, σ 2] + f ![σ 0, σ 1, -σ 2] +
  f ![-σ 0, -σ 1, σ 2] + f ![-σ 0, σ 1, -σ 2] + f ![σ 0, -σ 1, -σ 2] + f ![-σ 0, -σ 1, -σ 2]
def prm (f : Fn) : Fn := fun σ => f ![σ 0, σ 1, σ 2] + f ![σ 1, σ 0, σ 2] + f ![σ 0, σ 2, σ 1] + f ![σ 2, σ 1, σ 0] + f ![σ 1, σ 2, σ 0] + f ![σ 2, σ 0, σ 1]

theorem sgns_mn (t : ℕ × ℕ × ℕ) : sgns (mn t) = fun σ => ((1 + (-1) ^ t.1) * (1 + (-1) ^ t.2.1) * (1 + (-1) ^ t.2.2)) * mn t σ := by
  funext σ
  have n (a : ℝ) (k : ℕ) : (-a) ^ k = (-1) ^ k * a ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  simp only [sgns, mn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [n (σ 0), n (σ 1), n (σ 2)]
  ring

/-- The averaged monomial. -/
theorem avg_mn (t : ℕ × ℕ × ℕ) : (prm (sgns (mn t)) = 0) ∨ ∃ i j k, t = (2 * i, 2 * j, 2 * k) ∧ prm (sgns (mn t)) = (8 : ℝ) • six i j k := by
  rw [sgns_mn]
  obtain ⟨a, b, c⟩ := t
  have z (n : ℕ) (h : ¬ Even n) : (1 : ℝ) + (-1) ^ n = 0 := by rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; norm_num
  by_cases ha : Even a
  · by_cases hb : Even b
    · by_cases hc : Even c
      · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; obtain ⟨k, rfl⟩ := hc
        refine Or.inr ⟨i, j, k, by simp only [two_mul], ?_⟩
        funext σ
        have o (i : ℕ) : (1 : ℝ) + (-1) ^ (i + i) = 2 := by rw [Even.neg_one_pow ⟨i, rfl⟩]; norm_num
        simp only [prm, mn, six, o, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, ← pow_mul, two_mul]; ring
      · left; funext σ; simp only [prm, z c hc, mul_zero, zero_mul, add_zero]; rfl
    · left; funext σ; simp only [prm, z b hb, mul_zero, zero_mul, add_zero]; rfl
  · left; funext σ; simp only [prm, z a ha, zero_mul, add_zero]; rfl

def avgL : Fn →ₗ[ℝ] Fn where
  toFun f := prm (sgns f)
  map_add' f g := by funext σ; simp only [prm, sgns, Pi.add_apply]; ring
  map_smul' r f := by funext σ; simp only [prm, sgns, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem avg_odd {N : ℕ} (hN : ¬ Even N) {f : Fn} (hf : f ∈ Mon N) : avgL f = 0 := by
  have : Mon N ≤ LinearMap.ker avgL := Submodule.span_le.mpr (by
    rintro _ ⟨t, ht, rfl⟩
    rcases avg_mn t with h | ⟨i, j, k, h, _⟩
    · exact h
    · exact absurd ⟨i + j + k, by rw [← ht, h]; ring⟩ hN)
  exact this hf
theorem avg_even {q : ℕ} {f : Fn} (hf : f ∈ Mon (2 * q)) : avgL f ∈ SP q := by
  have : Mon (2 * q) ≤ (SP q).comap avgL := Submodule.span_le.mpr (by
    rintro _ ⟨t, ht, rfl⟩
    change prm (sgns (mn t)) ∈ SP q
    rcases avg_mn t with h | ⟨i, j, k, h, h'⟩
    · rw [h]; exact (SP q).zero_mem
    · rw [h']
      have e : i + j + k = q := by rw [h] at ht; dsimp only at ht; omega
      rw [← e]; exact (SP _).smul_mem _ (six_mem i j k))
  exact this hf

/-! ### Invariant functions -/

theorem dg_flip {f : Pt → ℝ} (hf : Inv f) (a : Fin 3) (σ : Fin 3 → ℝ) : f (dg fun b => if b = a then -σ b else σ b) = f (dg σ) := by
  rw [← FCP.QuarticForm.flip, hf.row (embed a) 3 (by fin_cases a <;> decide)]
theorem dg_01 {f : Pt → ℝ} (hf : Inv f) (σ : Fin 3 → ℝ) : f (dg ![σ 1, σ 0, σ 2]) = f (dg σ) := by
  rw [← swap01, hf.col 0 1 (by decide), hf.row 0 1 (by decide)]
theorem dg_12 {f : Pt → ℝ} (hf : Inv f) (σ : Fin 3 → ℝ) : f (dg ![σ 0, σ 2, σ 1]) = f (dg σ) := by
  rw [← swap12, hf.col 1 2 (by decide), hf.row 1 2 (by decide)]

theorem avg_inv {f : Pt → ℝ} (hf : Inv f) : avgL (fun σ => f (dg σ)) = (48 : ℝ) • fun σ => f (dg σ) := by
  have p0 (a b c : ℝ) : f (dg ![-a, b, c]) = f (dg ![a, b, c]) := by
    rw [← dg_flip hf 0 ![a, b, c]]; congr 2; funext i; fin_cases i <;> simp
  have p1 (a b c : ℝ) : f (dg ![a, -b, c]) = f (dg ![a, b, c]) := by
    rw [← dg_flip hf 1 ![a, b, c]]; congr 2; funext i; fin_cases i <;> simp
  have p2 (a b c : ℝ) : f (dg ![a, b, -c]) = f (dg ![a, b, c]) := by
    rw [← dg_flip hf 2 ![a, b, c]]; congr 2; funext i; fin_cases i <;> simp
  have q0 (a b c : ℝ) : f (dg ![b, a, c]) = f (dg ![a, b, c]) := dg_01 hf ![a, b, c]
  have q1 (a b c : ℝ) : f (dg ![a, c, b]) = f (dg ![a, b, c]) := dg_12 hf ![a, b, c]
  funext σ
  have e : σ = ![σ 0, σ 1, σ 2] := by funext i; fin_cases i <;> rfl
  change prm (sgns _) σ = (48 : ℝ) * f (dg σ)
  conv_rhs => rw [e]
  simp only [prm, sgns, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, p0, p1, p2]
  have r1 := q0 (σ 0) (σ 1) (σ 2)
  have r2 := q1 (σ 0) (σ 1) (σ 2)
  have r3 : f (dg ![σ 1, σ 2, σ 0]) = f (dg ![σ 0, σ 1, σ 2]) := (q1 (σ 1) (σ 0) (σ 2)).trans r1
  have r4 : f (dg ![σ 2, σ 0, σ 1]) = f (dg ![σ 0, σ 1, σ 2]) := (q0 (σ 0) (σ 2) (σ 1)).trans r2
  have r5 : f (dg ![σ 2, σ 1, σ 0]) = f (dg ![σ 0, σ 1, σ 2]) := (q0 (σ 1) (σ 2) (σ 0)).trans r3
  rw [r1, r2, r3, r4, r5]; ring

/-- **Odd degree: the invariant function vanishes.** -/
theorem form_odd {f : Pt → ℝ} (hf : Inv f) (cf : Continuous f) {N : ℕ} (hN : ¬ Even N) (hp : (fun σ => f (dg σ)) ∈ Mon N) (x : Pt) : f x = 0 := by
  obtain ⟨σ, h, -⟩ := diagonal₃ cf hf x
  have a := congrFun ((avg_inv hf).symm.trans (avg_odd hN hp)) σ
  change (48 : ℝ) * f (dg σ) = 0 at a
  rw [← h]; linarith

/-- **Even degree: a polynomial in the three scalars.** -/
theorem form_even {f : Pt → ℝ} (hf : Inv f) (cf : Continuous f) {q : ℕ} (hp : (fun σ => f (dg σ)) ∈ Mon (2 * q)) :
    ∃ c : ℕ × ℕ × ℕ → ℝ, ∀ x, f x = ∑ t ∈ idx q, c t * (ss x ^ t.1 * uu x ^ t.2.1 * vv x ^ t.2.2) := by
  have a := avg_even hp
  rw [avg_inv hf] at a
  have b := (SP q).smul_mem (1 / 48 : ℝ) a
  rw [smul_smul, show (1 / 48 * 48 : ℝ) = 1 by norm_num, one_smul] at b
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp b
  refine ⟨c, fun x => ?_⟩
  obtain ⟨σ, h0, h1, h2, h3⟩ := diagonal₃ cf hf x
  have k := congrFun hc σ
  rw [← h0, ← h1, ← h2, ← h3, ← k, Finset.sum_apply, ss_dg, uu_dg, vv_dg]
  exact sum_congr rfl fun t _ => rfl

/-! ### Powers of the field -/
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- `Σ_p x_p K_p`. -/
def Fd (T : Idx → V →L[ℂ] V) (x : Pt) (w : V) : V := ∑ p, x p • KC T p w
def up (T : Idx → V →L[ℂ] V) (v : V) (x : Pt) (n : ℕ) : V := (Fd T x)^[n] v
def mom (T : Idx → V →L[ℂ] V) (v : V) (m n : ℕ) (x : Pt) : ℝ := rp (up T v x m) (up T v x n)

theorem Fd_H (T : Idx → V →L[ℂ] V) (x : Pt) (w : V) : Fd T x w = H (K (lin T)) x w := by
  unfold Fd; rw [H_apply]; simp only [KC_apply]
theorem up_succ (T : Idx → V →L[ℂ] V) (v : V) (x : Pt) (n : ℕ) : up T v x (n + 1) = Fd T x (up T v x n) := Function.iterate_succ_apply' _ _ _

/-- A real-linear bounded operator along a curve. -/
theorem clm_curve (A : V →L[ℂ] V) {u : ℝ → V} {u' : V} {t : ℝ} (h : HasDerivAt u u' t) : HasDerivAt (fun t => A (u t)) (A u') t :=
  ((A.restrictScalars ℝ).hasFDerivAt (x := u t)).comp_hasDerivAt t h

theorem up_deriv {T : Idx → V →L[ℂ] V} {v : V} {G : Module.End ℂ V} (hv : G v = 0) {g : Pt → Pt} {c : ℝ}
    (hg : ∀ y w, H (K (lin T)) (g y) w = ((c : ℂ) * Complex.I) • (G (H (K (lin T)) y w) - H (K (lin T)) y (G w))) {γ : ℝ → Pt}
    (h : ∀ t p, HasDerivAt (fun t => γ t p) (g (γ t) p) t) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => up T v (γ t) n) (((c : ℂ) * Complex.I) • G (up T v (γ t) n)) t := by
  induction n generalizing t with
  | zero => change HasDerivAt (fun _ => v) (_ • G v) t; rw [hv, smul_zero]; exact hasDerivAt_const t v
  | succ n ih =>
    have d : HasDerivAt (fun t => ∑ p, γ t p • KC T p (up T v (γ t) n))
        (∑ p, (γ t p • KC T p (((c : ℂ) * Complex.I) • G (up T v (γ t) n)) + g (γ t) p • KC T p (up T v (γ t) n))) t :=
      HasDerivAt.fun_sum fun p _ => (h t p).smul (clm_curve (KC T p) (ih t))
    have e : (∑ p, (γ t p • KC T p (((c : ℂ) * Complex.I) • G (up T v (γ t) n)) + g (γ t) p • KC T p (up T v (γ t) n))) = ((c : ℂ) * Complex.I) • G (up T v (γ t) (n + 1)) := by
      rw [sum_add_distrib]
      change Fd T (γ t) _ + Fd T (g (γ t)) _ = _
      rw [up_succ, Fd_H, Fd_H, Fd_H, hg, map_smul, ← smul_add]; congr 1; abel
    rw [e] at d
    rw [show (fun t => up T v (γ t) (n + 1)) = fun t => ∑ p, γ t p • KC T p (up T v (γ t) n) from funext fun t => up_succ T v (γ t) n]
    exact d

theorem mom_const {T : Idx → V →L[ℂ] V} {v : V} {G : Module.End ℂ V} (hG : Sym G) (hv : G v = 0) {g : Pt → Pt} {c : ℝ}
    (hg : ∀ y w, H (K (lin T)) (g y) w = ((c : ℂ) * Complex.I) • (G (H (K (lin T)) y w) - H (K (lin T)) y (G w))) {γ : ℝ → Pt}
    (h : ∀ t p, HasDerivAt (fun t => γ t p) (g (γ t) p) t) (m n : ℕ) (t : ℝ) : mom T v m n (γ t) = mom T v m n (γ 0) := by
  have d (t : ℝ) : HasDerivAt (fun t => mom T v m n (γ t)) 0 t := by
    have h2 := (up_deriv hv hg h m t).inner ℂ (up_deriv hv hg h n t)
    have z : ⟪up T v (γ t) m, ((c : ℂ) * Complex.I) • G (up T v (γ t) n)⟫_ℂ + ⟪((c : ℂ) * Complex.I) • G (up T v (γ t) m), up T v (γ t) n⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, hG, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [z] at h2
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2
    rw [map_zero] at h3
    exact h3
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0

theorem up_cont (T : Idx → V →L[ℂ] V) (v : V) (n : ℕ) : Continuous fun x => up T v x n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [up_succ, Fd]
    exact continuous_finsetSum _ fun p _ => (continuous_apply p).smul ((KC T p).continuous.comp ih)
theorem mom_cont (T : Idx → V →L[ℂ] V) (v : V) (m n : ℕ) : Continuous (mom T v m n) :=
  Complex.continuous_re.comp ((up_cont T v m).inner (up_cont T v n))

section Inv
variable {T : Idx → V →L[ℂ] V} (hT : Maj T) {v : V} (hS : ∀ i j, Sv T i j v = 0) (hC : ∀ a, Cv T a v = 0)
include hT hS hC
/-- **Every moment is invariant.** -/
theorem mom_inv (m n : ℕ) : Inv (mom T v m n) where
  row i j h t x := by
    have k := mom_const (S_sym (sym_lin hT.adj) i j) (hS i j) (H_row (car_lin hT.car) h) (γ := fun t => rowRot i j t x) (rowRot_deriv h x) m n t
    simpa only [rowRot_zero] using k
  col b c h t x := by
    obtain ⟨a, r, e⟩ := H_col (car_lin hT.car) h
    have k := mom_const (C_sym (sym_lin hT.adj) a) (hC a) e (γ := fun t => colRot b c t x) (colRot_deriv h x) m n t
    simpa only [colRot_zero] using k
end Inv

/-! ### Polynomials on diagonal points -/
def VMon (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (n : ℕ) : Submodule ℝ ((Fin 3 → ℝ) → V) :=
  Submodule.span ℝ {f | ∃ (t : ℕ × ℕ × ℕ) (w : V), t.1 + t.2.1 + t.2.2 = n ∧ f = fun σ => mn t σ • w}

theorem vmon_step (A : V →L[ℂ] V) (a : Fin 3) {n : ℕ} {f : (Fin 3 → ℝ) → V} (hf : f ∈ VMon V n) : (fun σ => σ a • A (f σ)) ∈ VMon V (n + 1) := by
  let L : ((Fin 3 → ℝ) → V) →ₗ[ℝ] ((Fin 3 → ℝ) → V) :=
    { toFun := fun f σ => σ a • A (f σ)
      map_add' := fun f g => by funext σ; simp only [Pi.add_apply, map_add, smul_add]
      map_smul' := fun r f => by
        funext σ; simp only [Pi.smul_apply, RingHom.id_apply]
        rw [← Complex.coe_smul r (f σ), map_smul, Complex.coe_smul, smul_comm] }
  have : VMon V n ≤ (VMon V (n + 1)).comap L := Submodule.span_le.mpr (by
    rintro _ ⟨t, w, ht, rfl⟩
    have e : L (fun σ => mn t σ • w) = fun σ => (σ a * mn t σ) • A w := by
      funext σ; change σ a • A (mn t σ • w) = _
      rw [← Complex.coe_smul (mn t σ) w, map_smul, Complex.coe_smul, smul_smul]
    change L _ ∈ VMon V (n + 1)
    rw [e]
    refine Submodule.subset_span ?_
    obtain ⟨i, j, k⟩ := t
    dsimp only at ht
    fin_cases a
    · exact ⟨(i + 1, j, k), A w, by dsimp only; omega, by funext σ; simp only [mn]; congr 1; simp only [Fin.zero_eta]; ring⟩
    · exact ⟨(i, j + 1, k), A w, by dsimp only; omega, by funext σ; simp only [mn]; congr 1; simp only [Fin.mk_one]; ring⟩
    · exact ⟨(i, j, k + 1), A w, by dsimp only; omega, by funext σ; simp only [mn]; congr 1; simp only [Fin.reduceFinMk]; ring⟩)
  exact this hf

theorem up_mon (T : Idx → V →L[ℂ] V) (v : V) (n : ℕ) : (fun σ => up T v (dg σ) n) ∈ VMon V n := by
  induction n with
  | zero => exact Submodule.subset_span ⟨(0, 0, 0), v, rfl, by funext σ; simp [mn, up]⟩
  | succ n ih =>
    have e : (fun σ => up T v (dg σ) (n + 1)) = (fun σ => σ 0 • KC T (0, 0) (up T v (dg σ) n)) + (fun σ => σ 1 • KC T (1, 1) (up T v (dg σ) n)) + fun σ => σ 2 • KC T (2, 2) (up T v (dg σ) n) := by
      funext σ; rw [up_succ, Fd_H, H_dg]; simp only [← KC_apply]; rfl
    rw [e]
    exact (VMon V (n + 1)).add_mem ((VMon V (n + 1)).add_mem (vmon_step _ 0 ih) (vmon_step _ 1 ih)) (vmon_step _ 2 ih)

theorem rp_mon {m n : ℕ} {f g : (Fin 3 → ℝ) → V} (hf : f ∈ VMon V m) (hg : g ∈ VMon V n) : (fun σ => rp (f σ) (g σ)) ∈ Mon (m + n) := by
  induction hf using Submodule.span_induction with
  | zero => convert (Mon (m + n)).zero_mem using 1; funext σ; simp [rp]
  | add a b _ _ ha hb => convert (Mon (m + n)).add_mem ha hb using 1; funext σ; exact rp_add_left _ _ _
  | smul r a _ ha => convert (Mon (m + n)).smul_mem r ha using 1; funext σ; exact rp_smul_left _ _ _
  | mem a ha =>
    obtain ⟨t, w, ht, rfl⟩ := ha
    induction hg using Submodule.span_induction with
    | zero => convert (Mon (m + n)).zero_mem using 1; funext σ; simp [rp]
    | add a b _ _ ha hb => convert (Mon (m + n)).add_mem ha hb using 1; funext σ; exact rp_add_right _ _ _
    | smul r a _ ha => convert (Mon (m + n)).smul_mem r ha using 1; funext σ; exact rp_smul_right _ _ _
    | mem b hb =>
      obtain ⟨t', w', ht', rfl⟩ := hb
      have : (fun σ => rp (mn t σ • w) (mn t' σ • w')) = (rp w w') • mn (t.1 + t'.1, t.2.1 + t'.2.1, t.2.2 + t'.2.2) := by
        funext σ; rw [rp_smul_left, rp_smul_right]; simp only [mn, Pi.smul_apply, smul_eq_mul, pow_add]; ring
      rw [this]
      exact (Mon (m + n)).smul_mem _ (Submodule.subset_span ⟨_, by dsimp only; omega, rfl⟩)

theorem mom_mon (T : Idx → V →L[ℂ] V) (v : V) (m n : ℕ) : (fun σ => mom T v m n (dg σ)) ∈ Mon (m + n) := rp_mon (up_mon T v m) (up_mon T v n)

section Main
variable {T : Idx → V →L[ℂ] V} (hT : Maj T) {v : V} (hS : ∀ i j, Sv T i j v = 0) (hC : ∀ a, Cv T a v = 0)
include hT hS hC
/-- **Moments of odd total degree vanish.** -/
theorem mom_odd {m n : ℕ} (h : ¬ Even (m + n)) (x : Pt) : mom T v m n x = 0 :=
  form_odd (mom_inv hT hS hC m n) (mom_cont T v m n) h (mom_mon T v m n) x
/-- **Moments of even total degree are polynomials in `s, u, v`.** -/
theorem mom_even {m n q : ℕ} (h : m + n = 2 * q) : ∃ c : ℕ × ℕ × ℕ → ℝ, ∀ x, mom T v m n x = ∑ t ∈ idx q, c t * (ss x ^ t.1 * uu x ^ t.2.1 * vv x ^ t.2.2) :=
  form_even (mom_inv hT hS hC m n) (mom_cont T v m n) (by rw [← h]; exact mom_mon T v m n)
end Main

/-- The field is symmetric, so only the total degree matters. -/
theorem Fd_sym {T : Idx → V →L[ℂ] V} (hT : Maj T) (x : Pt) (a b : V) : rp (Fd T x a) b = rp a (Fd T x b) := by
  unfold rp; rw [Fd_H, Fd_H, H_sym (sym_lin hT.adj)]
theorem mom_shift {T : Idx → V →L[ℂ] V} (hT : Maj T) (v : V) (m n : ℕ) (x : Pt) : mom T v (m + 1) n x = mom T v m (n + 1) x := by
  unfold mom; rw [up_succ, up_succ, Fd_sym hT]
theorem mom_diag {T : Idx → V →L[ℂ] V} (hT : Maj T) (v : V) {q : ℕ} (x : Pt) : ∀ k m n, m = q + k → m + n = 2 * q → mom T v m n x = ‖up T v x q‖ ^ 2 ∧ mom T v n m x = ‖up T v x q‖ ^ 2
  | 0, m, n, h, h' => by
    have : n = q := by omega
    subst this; subst h; exact ⟨rp_self _, rp_self _⟩
  | k + 1, m, n, h, h' => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨a, b⟩ := mom_diag (q := q) hT v x k m' (n + 1) (by omega) (by omega)
    exact ⟨(mom_shift hT v m' n x).trans a, (mom_shift hT v n m' x).symm.trans b⟩

#print axioms mom_odd
#print axioms mom_even
#print axioms mom_diag

end
end FCP.InvariantPowers
