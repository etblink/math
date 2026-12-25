import ValleyAlgebra

/-! LOCAL CANDIDATE, not qualified. Trial functions in the valley, and their first derivatives.

`x_1 ∈ ℝ³` is the valley coordinate, the other eight `x_j` are transverse. For a smooth compactly supported `Φ` on `ℝ³`

  `trial n k Φ x = exp(i k |x_1| - Σ_j |x_1 × x_j|² / (√2 |x_1|)) η(Σ_{j≠1} |x_j|² / n²) Φ(x_1 / n⁴)`,

with `|x_1|` replaced by a smooth function near `x_1 = 0`. Calculus only. -/
set_option autoImplicit false

namespace FCP.ValleyTrial
noncomputable section
open Complex Filter Topology FCP.ValleyAlgebra

abbrev P := EuclideanSpace ℝ (Fin 9 × Fin 3)

/-- The nine colour vectors. -/
def co (x : P) (i : Fin 9) (A : Fin 3) : ℝ := x (i, A)
def pp (x : P) : ℝ := ∑ A, co x 1 A ^ 2
def zz (x : P) : ℝ := ∑ i, ∑ A, if i = 1 then 0 else co x i A ^ 2
def cc (x : P) : ℝ := ∑ i, ∑ A, cr (co x 1) (co x i) A ^ 2

/-- A smooth positive function of `s ∈ ℝ` equal to `√s` for `s ≥ 1`, used at `s ≥ 0`. -/
def rad (s : ℝ) : ℝ := Real.sqrt (Real.exp (-s) * (1 - Real.smoothTransition (2 * s - 1)) + s * Real.smoothTransition (2 * s - 1))

theorem rad_arg (s : ℝ) : 0 < Real.exp (-s) * (1 - Real.smoothTransition (2 * s - 1)) + s * Real.smoothTransition (2 * s - 1) := by
  by_cases h : 2 * s - 1 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h]; simp [Real.exp_pos]
  · push Not at h
    have h1 := Real.smoothTransition.pos_of_pos h
    have h2 := Real.smoothTransition.le_one (2 * s - 1)
    have h3 : 0 < s := by linarith
    have h4 := mul_nonneg (Real.exp_pos (-s)).le (sub_nonneg.mpr h2)
    have h5 := mul_pos h3 h1
    linarith

theorem rad_pos (s : ℝ) : 0 < rad s := Real.sqrt_pos.mpr (rad_arg s)

theorem rad_eq {s : ℝ} (h : 1 ≤ s) : rad s = Real.sqrt s := by
  unfold rad; rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero, zero_add, mul_one]

theorem rad_contDiff {n : ℕ∞} : ContDiff ℝ n rad := by
  have h1 : ContDiff ℝ n fun s : ℝ => Real.smoothTransition (2 * s - 1) := Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold rad
  exact ContDiff.sqrt (((by fun_prop : ContDiff ℝ n fun s : ℝ => Real.exp (-s)).mul (contDiff_const.sub h1)).add (contDiff_id.mul h1)) fun s => (rad_arg s).ne'

theorem rad_deriv {s : ℝ} (h : 1 < s) : HasDerivAt rad (1 / (2 * Real.sqrt s)) s :=
  (Real.hasDerivAt_sqrt (by linarith)).congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun _ ht => rad_eq (le_of_lt ht))

/-- Cut-off in the transverse size. -/
def cut (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

theorem cut_contDiff {n : ℕ∞} : ContDiff ℝ n cut := Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The Gaussian exponent. -/
def gg (x : P) : ℝ := cc x / (Real.sqrt 2 * rad (pp x))

theorem cc_nonneg (x : P) : 0 ≤ cc x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem pp_nonneg (x : P) : 0 ≤ pp x := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem zz_nonneg (x : P) : 0 ≤ zz x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
theorem gg_nonneg (x : P) : 0 ≤ gg x := div_nonneg (cc_nonneg x) (mul_nonneg (Real.sqrt_nonneg _) (rad_pos _).le)

theorem norm_eq (x : P) : ‖x‖ ^ 2 = pp x + zz x := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  unfold pp zz co
  rw [Fin.sum_univ_succAbove _ (1 : Fin 9), Fin.sum_univ_succAbove (fun i => ∑ A, if i = 1 then 0 else x (i, A) ^ 2) (1 : Fin 9)]
  simp only [Real.norm_eq_abs, sq_abs, ite_true, Finset.sum_const_zero, zero_add]
  congr 1

theorem co_contDiff {n : ℕ∞} (i : Fin 9) (A : Fin 3) : ContDiff ℝ n fun x : P => co x i A := (EuclideanSpace.proj (𝕜 := ℝ) (i, A)).contDiff

theorem pp_contDiff {n : ℕ∞} : ContDiff ℝ n pp := ContDiff.sum fun A _ => (co_contDiff 1 A).pow 2
theorem zz_contDiff {n : ℕ∞} : ContDiff ℝ n zz := ContDiff.sum fun i _ => ContDiff.sum fun A _ => by
  by_cases h : i = 1
  · simp only [ite_eq_left h]; exact contDiff_const
  · simp only [ite_eq_right h]; exact (co_contDiff i A).pow 2
theorem cr_contDiff {n : ℕ∞} (i j : Fin 9) (A : Fin 3) : ContDiff ℝ n fun x : P => cr (co x i) (co x j) A := by
  have h := fun i A => co_contDiff (n := n) i A
  fin_cases A
  · exact ((h i 1).mul (h j 2)).sub ((h i 2).mul (h j 1))
  · exact ((h i 2).mul (h j 0)).sub ((h i 0).mul (h j 2))
  · exact ((h i 0).mul (h j 1)).sub ((h i 1).mul (h j 0))
theorem cc_contDiff {n : ℕ∞} : ContDiff ℝ n cc := ContDiff.sum fun i _ => ContDiff.sum fun A _ => (cr_contDiff 1 i A).pow 2
theorem gg_contDiff {n : ℕ∞} : ContDiff ℝ n gg :=
  cc_contDiff.div (contDiff_const.mul (rad_contDiff.comp pp_contDiff)) fun x => (mul_pos (by positivity) (rad_pos _)).ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The scalar factor. -/
def amp (n k : ℝ) (x : P) : ℂ := Complex.exp (I * ((k * rad (pp x) : ℝ) : ℂ) - ((gg x : ℝ) : ℂ)) * ((cut (zz x / n ^ 2) : ℝ) : ℂ)

/-- The valley coordinate, rescaled. -/
def val (n : ℝ) (x : P) : Fin 3 → ℝ := fun A => (n ^ 4)⁻¹ * co x 1 A

def trial (n k : ℝ) (Φ : (Fin 3 → ℝ) → E) (x : P) : E := amp n k x • Φ (val n x)

theorem amp_contDiff (n k : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (amp n k) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : P => ((k * rad (pp x) : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (rad_contDiff.comp pp_contDiff))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x : P => ((gg x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp gg_contDiff
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun x : P => ((cut (zz x / n ^ 2) : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (cut_contDiff.comp (zz_contDiff.div_const _))
  exact ((contDiff_const.mul h1).sub h2).cexp.mul h3

theorem val_contDiff (n : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (val n) := contDiff_pi.mpr fun A => contDiff_const.mul (co_contDiff 1 A)

theorem trial_contDiff (n k : ℝ) {Φ : (Fin 3 → ℝ) → E} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) : ContDiff ℝ (⊤ : ℕ∞) (trial n k Φ) :=
  (amp_contDiff n k).smul (hΦ.comp (val_contDiff n))

theorem amp_norm (n k : ℝ) (x : P) : ‖amp n k x‖ = Real.exp (-gg x) * cut (zz x / n ^ 2) := by
  unfold amp
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ cut _ from Real.smoothTransition.nonneg _)]
  congr 2
  simp

/-- Size of the argument of `Φ`. -/
def sz (u : Fin 3 → ℝ) : ℝ := ∑ A, u A ^ 2

theorem sz_val (n : ℝ) (x : P) : sz (val n x) = (n ^ 8)⁻¹ * pp x := by
  unfold sz val pp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => by rw [mul_pow, inv_pow, ← pow_mul]

/-- The shell: the region where trial functions live. -/
def shell (n : ℝ) (x : P) : Prop := n ^ 8 ≤ pp x ∧ pp x ≤ 64 * n ^ 8 ∧ zz x ≤ 2 * n ^ 2

theorem shell_closed (n : ℝ) : IsClosed {x : P | shell n x} :=
  (isClosed_le continuous_const (pp_contDiff (n := 0)).continuous).inter
    ((isClosed_le (pp_contDiff (n := 0)).continuous continuous_const).inter (isClosed_le (zz_contDiff (n := 0)).continuous continuous_const))

theorem trial_zero {n k : ℝ} (hn : 0 < n) {Φ : (Fin 3 → ℝ) → E} (h1 : ∀ u, sz u ≤ 1 → Φ u = 0) (h2 : ∀ u, 64 ≤ sz u → Φ u = 0) {x : P} (h : ¬ shell n x) : trial n k Φ x = 0 := by
  unfold trial
  have hn8 : 0 < n ^ 8 := by positivity
  by_cases a : n ^ 8 ≤ pp x
  · by_cases b : pp x ≤ 64 * n ^ 8
    · have c : 2 * n ^ 2 < zz x := by by_contra c; exact h ⟨a, b, not_lt.mp c⟩
      have d : amp n k x = 0 := by
        unfold amp cut
        rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, le_div_iff₀ (by positivity)]; exact c.le), Complex.ofReal_zero, mul_zero]
      rw [d, zero_smul]
    · rw [h2 _ (by rw [sz_val, le_inv_mul_iff₀ hn8]; linarith), smul_zero]
  · rw [h1 _ (by rw [sz_val, inv_mul_le_iff₀ hn8]; linarith), smul_zero]

theorem trial_compact {n k : ℝ} (hn : 0 < n) {Φ : (Fin 3 → ℝ) → E} (h1 : ∀ u, sz u ≤ 1 → Φ u = 0) (h2 : ∀ u, 64 ≤ sz u → Φ u = 0) : HasCompactSupport (trial n k Φ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) (Real.sqrt (64 * n ^ 8 + 2 * n ^ 2))) fun x hx => ?_
  have h3 : shell n x := by by_contra h; exact hx (trial_zero hn h1 h2 h)
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_eq]; linarith [h3.2.1, h3.2.2]

#print axioms trial_contDiff
#print axioms trial_compact
end
end FCP.ValleyTrial
