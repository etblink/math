import ValleyTrial

/-! LOCAL CANDIDATE, not qualified. Comparison of the integrals over the whole shell and over its core, by linear maps.

For three linear maps `(x_1, x_j) ↦ (λ x_1, x_j / 2)`, `λ = 2, 1, 1/2`, the Gaussian exponent at the image is at most half the one at `x`, and one of them sends a point of the shell into the
core, where the cut-offs are 1. A linear map changes integrals by a constant factor. So no Gaussian integral has to be computed. -/
set_option autoImplicit false

namespace FCP.ValleyTrial
noncomputable section
open Complex Filter Topology MeasureTheory FCP.ValleyAlgebra

/-- Multiply `x_1` by `a` and the other vectors by `b`. -/
def stretch (a b : ℝ) : P →ₗ[ℝ] P where
  toFun x := WithLp.toLp 2 fun p => (if p.1 = 1 then a else b) * x p
  map_add' x y := by ext p; change _ * (x p + y p) = _ * x p + _ * y p; ring
  map_smul' c x := by ext p; change _ * (c * x p) = c * (_ * x p); ring

theorem co_stretch (a b : ℝ) (x : P) (i : Fin 9) (A : Fin 3) : co (stretch a b x) i A = (if i = 1 then a else b) * co x i A := rfl

theorem stretch_det {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : LinearMap.det (stretch a b) ≠ 0 := by
  have h : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → (stretch a⁻¹ b⁻¹) ∘ₗ (stretch a b) = LinearMap.id := fun a b ha hb => by
    refine LinearMap.ext fun x => ?_
    ext p
    change (if p.1 = 1 then a⁻¹ else b⁻¹) * ((if p.1 = 1 then a else b) * x p) = x p
    split_ifs
    · rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    · rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  have h1 := congrArg LinearMap.det (h a b ha hb)
  rw [LinearMap.det_comp, LinearMap.det_id] at h1
  exact right_ne_zero_of_mul (h1 ▸ one_ne_zero)

theorem stretch_continuous (a b : ℝ) : Continuous (stretch a b) := LinearMap.continuous_of_finiteDimensional _

/-- Integrals change by a constant. -/
theorem stretch_integral {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {f : P → ℝ} (hf : Continuous f) : ∫ x, f (stretch a b x) = |(LinearMap.det (stretch a b))⁻¹| * ∫ x, f x := by
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure P) (stretch_det ha hb)
  have h2 : ∫ x, f (stretch a b x) = ∫ y, f y ∂(Measure.map (stretch a b) volume) :=
    (integral_map (stretch_continuous a b).aemeasurable hf.aestronglyMeasurable).symm
  rw [h2, h1, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

theorem pp_stretch (a b : ℝ) (x : P) : pp (stretch a b x) = a ^ 2 * pp x := by
  unfold pp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ => by rw [co_stretch, ite_eq_left rfl, mul_pow]

theorem zz_stretch (a b : ℝ) (x : P) : zz (stretch a b x) = b ^ 2 * zz x := by
  unfold zz
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun A _ => ?_
  by_cases h : i = 1
  · rw [ite_eq_left h, ite_eq_left h, mul_zero]
  · rw [ite_eq_right h, ite_eq_right h, co_stretch, ite_eq_right h, mul_pow]

theorem cc_stretch (a b : ℝ) (x : P) : cc (stretch a b x) = (a * b) ^ 2 * cc x := by
  unfold cc
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun A _ => ?_
  by_cases h : i = 1
  · have h0 : ∀ y : P, cr (co y 1) (co y i) A = 0 := fun y => by rw [h]; fin_cases A <;> simp [cr] <;> ring
    rw [h0, h0]; ring
  · have h1 : cr (co (stretch a b x) 1) (co (stretch a b x) i) A = (a * b) * cr (co x 1) (co x i) A := by
      have e1 : ∀ A, co (stretch a b x) 1 A = a * co x 1 A := fun A => by rw [co_stretch, ite_eq_left rfl]
      have e2 : ∀ A, co (stretch a b x) i A = b * co x i A := fun A => by rw [co_stretch, ite_eq_right h]
      fin_cases A <;> simp [cr, e1, e2] <;> ring
    rw [h1, mul_pow]

theorem gg_stretch {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) {x : P} (h1 : 1 ≤ pp x) (h2 : 1 ≤ a ^ 2 * pp x) : gg (stretch a (1 / 2) x) ≤ gg x / 2 := by
  have hs : 0 < Real.sqrt (pp x) := Real.sqrt_pos.mpr (by linarith)
  have e : gg (stretch a (1 / 2) x) = a / 4 * gg x := by
    unfold gg
    rw [cc_stretch, pp_stretch, rad_eq h2, rad_eq h1, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    field_simp; ring
  rw [e]; nlinarith [gg_nonneg x]

/-- The three factors. -/
def fac : Fin 3 → ℝ := ![2, 1, 1 / 2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Pointwise comparison.** -/
theorem exp_compare {Φ : Bool → (Fin 3 → ℝ) → E} {c : ℝ} (hc : 0 < c) (hΦ : ∀ u, 4 ≤ sz u → sz u ≤ 16 → c ≤ ‖Φ true u‖ ^ 2 + ‖Φ false u‖ ^ 2) {n k : ℝ} (hn : 2 ≤ n) {x : P} (hx : shell n x) :
    Real.exp (-gg x) ≤ c⁻¹ * ∑ l, ∑ τ, ‖trial n k (Φ τ) (stretch (fac l) (1 / 2) x)‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hn0 : 0 < n := by linarith
  have hn8 : (256 : ℝ) ≤ n ^ 8 := by have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn 8; norm_num at this; exact this
  have key : ∀ l, 0 < fac l → fac l ≤ 2 → 4 * n ^ 8 ≤ fac l ^ 2 * pp x → fac l ^ 2 * pp x ≤ 16 * n ^ 8 →
      Real.exp (-gg x) ≤ c⁻¹ * ∑ τ, ‖trial n k (Φ τ) (stretch (fac l) (1 / 2) x)‖ ^ 2 := fun l a1 a2 a3 a4 => by
    have b1 := gg_stretch a1 a2 (x := x) (by linarith) (by linarith)
    have b2 : cut (zz (stretch (fac l) (1 / 2) x) / n ^ 2) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have : zz (stretch (fac l) (1 / 2) x) / n ^ 2 ≤ 1 := by rw [zz_stretch, div_le_one (by positivity)]; nlinarith
      linarith
    have b3 := hΦ (val n (stretch (fac l) (1 / 2) x)) (by rw [sz_val, pp_stretch, le_inv_mul_iff₀ (by positivity)]; linarith) (by rw [sz_val, pp_stretch, inv_mul_le_iff₀ (by positivity)]; linarith)
    have b4 : ∀ τ, ‖trial n k (Φ τ) (stretch (fac l) (1 / 2) x)‖ ^ 2 = Real.exp (-gg (stretch (fac l) (1 / 2) x)) ^ 2 * ‖Φ τ (val n (stretch (fac l) (1 / 2) x))‖ ^ 2 := fun τ => by
      unfold trial; rw [norm_smul, amp_norm, b2, mul_one, mul_pow]
    rw [Fintype.sum_bool, b4, b4, ← mul_add]
    have b5 : Real.exp (-gg x) ≤ Real.exp (-gg (stretch (fac l) (1 / 2) x)) ^ 2 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
    rw [le_inv_mul_iff₀ hc, mul_comm c]
    exact mul_le_mul b5 b3 hc.le (by positivity)
  have hs : ∀ l, c⁻¹ * ∑ τ, ‖trial n k (Φ τ) (stretch (fac l) (1 / 2) x)‖ ^ 2 ≤ c⁻¹ * ∑ l, ∑ τ, ‖trial n k (Φ τ) (stretch (fac l) (1 / 2) x)‖ ^ 2 := fun l =>
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => ∑ τ, ‖trial n k (Φ τ) (stretch (fac l) (1 / 2) x)‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ l)) (inv_pos.mpr hc).le
  have f0 : fac 0 = 2 := rfl
  have f1 : fac 1 = 1 := rfl
  have f2 : fac 2 = 1 / 2 := rfl
  rcases le_total (pp x) (4 * n ^ 8) with a | a
  · exact (key 0 (by rw [f0]; norm_num) (by rw [f0]) (by rw [f0]; linarith) (by rw [f0]; linarith)).trans (hs 0)
  · rcases le_total (pp x) (16 * n ^ 8) with b | b
    · exact (key 1 (by rw [f1]; norm_num) (by rw [f1]; norm_num) (by rw [f1]; linarith) (by rw [f1]; linarith)).trans (hs 1)
    · exact (key 2 (by rw [f2]; norm_num) (by rw [f2]; norm_num) (by rw [f2]; linarith) (by rw [f2]; linarith)).trans (hs 2)

theorem fac_ne (l : Fin 3) : fac l ≠ 0 := by fin_cases l <;> simp [fac]

/-- The constant of the integral comparison. -/
def detc : ℝ := ∑ l, |(LinearMap.det (stretch (fac l) (1 / 2)))⁻¹|

theorem detc_nonneg : 0 ≤ detc := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem trial_integrable {n k : ℝ} (hn : 0 < n) {Φ : (Fin 3 → ℝ) → E} (h : ContDiff ℝ (⊤ : ℕ∞) Φ) (h1 : ∀ u, sz u ≤ 1 → Φ u = 0) (h2 : ∀ u, 64 ≤ sz u → Φ u = 0) :
    Integrable (fun x => ‖trial n k Φ x‖ ^ 2) (volume : Measure P) :=
  ((trial_contDiff n k h).continuous.norm.pow 2).integrable_of_hasCompactSupport ((trial_compact (k := k) hn h1 h2).mono fun x hx h3 => hx (by
    change ‖trial n k Φ x‖ ^ 2 = 0
    rw [show trial n k Φ x = 0 from h3, norm_zero]; norm_num))

/-- **Integral comparison.** -/
theorem integral_compare {Φ : Bool → (Fin 3 → ℝ) → E} {c : ℝ} (hc : 0 < c) (hΦ : ∀ u, 4 ≤ sz u → sz u ≤ 16 → c ≤ ‖Φ true u‖ ^ 2 + ‖Φ false u‖ ^ 2) (h : ∀ τ, ContDiff ℝ (⊤ : ℕ∞) (Φ τ))
    (h1 : ∀ τ u, sz u ≤ 1 → Φ τ u = 0) (h2 : ∀ τ u, 64 ≤ sz u → Φ τ u = 0) {n k : ℝ} (hn : 2 ≤ n) {f : P → ℝ} {D : ℝ} (hD : 0 ≤ D) (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ x, shell n x → f x ≤ D * Real.exp (-gg x)) (hf1 : ∀ x, ¬ shell n x → f x = 0) :
    ∫ x, f x ≤ D * c⁻¹ * detc * ∑ τ, ∫ x, ‖trial n k (Φ τ) x‖ ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hI := fun τ => trial_integrable (k := k) hn0 (h τ) (h1 τ) (h2 τ)
  have hcont : ∀ τ, Continuous fun x => ‖trial n k (Φ τ) x‖ ^ 2 := fun τ => (trial_contDiff n k (h τ)).continuous.norm.pow 2
  have hJ : ∀ l τ, Integrable (fun x => ‖trial n k (Φ τ) (stretch (fac l) (1 / 2) x)‖ ^ 2) (volume : Measure P) := fun l τ => by
    have a1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure P) (stretch_det (fac_ne l) (by norm_num : (1 / 2 : ℝ) ≠ 0))
    have a2 : Integrable (fun x => ‖trial n k (Φ τ) x‖ ^ 2) (Measure.map (stretch (fac l) (1 / 2)) (volume : Measure P)) := by
      rw [a1]; exact (hI τ).smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure (hcont τ).aestronglyMeasurable (stretch_continuous _ _).aemeasurable).mp a2
  have h3 : ∀ x, f x ≤ D * (c⁻¹ * ∑ l, ∑ τ, ‖trial n k (Φ τ) (stretch (fac l) (1 / 2) x)‖ ^ 2) := fun x => by
    by_cases hx : shell n x
    · exact (hf x hx).trans (mul_le_mul_of_nonneg_left (exp_compare hc hΦ hn hx) hD)
    · rw [hf1 x hx]; exact mul_nonneg hD (mul_nonneg (inv_pos.mpr hc).le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h4 : Integrable (fun x => D * (c⁻¹ * ∑ l, ∑ τ, ‖trial n k (Φ τ) (stretch (fac l) (1 / 2) x)‖ ^ 2)) (volume : Measure P) :=
    ((integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun τ _ => hJ l τ).const_mul _).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall hf0) h4 (Eventually.of_forall h3)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun l _ => integrable_finsetSum _ fun τ _ => hJ l τ]
  have h5 : ∀ l, ∫ x, ∑ τ, ‖trial n k (Φ τ) (stretch (fac l) (1 / 2) x)‖ ^ 2 = |(LinearMap.det (stretch (fac l) (1 / 2)))⁻¹| * ∑ τ, ∫ x, ‖trial n k (Φ τ) x‖ ^ 2 := fun l => by
    rw [integral_finsetSum _ fun τ _ => hJ l τ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => stretch_integral (fac_ne l) (by norm_num) (hcont τ)
  simp only [h5]
  rw [← Finset.sum_mul]
  unfold detc; ring

#print axioms exp_compare
#print axioms integral_compare
end
end FCP.ValleyTrial
