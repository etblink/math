import Rotated

/-! LOCAL CANDIDATE, not qualified. Obligations W3 (norm of `h f` from below) and W4 (one charge applied to `h f`). -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.Estimate
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData MeasureTheory FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.Rotated
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator
attribute [local instance] pairedRotationAmbient_topologicalGroup

local notation "M" => pairedAlgebraData
local notation "avg" => pairedRotationHaarProjection
local notation "Smooth" => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Any pair of axes can be turned into the first two. -/

/-- A permutation with `0 ↦ a`, `1 ↦ b`. -/
def perm (a b : Fin 9) : Equiv.Perm (Fin 9) := Equiv.swap (Equiv.swap 0 a 1) b * Equiv.swap 0 a

theorem perm_zero {a b : Fin 9} (h : a ≠ b) : perm a b 0 = a := by
  unfold perm
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  refine Equiv.swap_apply_of_ne_of_ne (fun h1 => ?_) h
  have := congrArg (Equiv.swap 0 a) h1
  rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
  exact absurd this (by decide)

theorem perm_one (a b : Fin 9) : perm a b 1 = b := by unfold perm; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- The sign that makes the determinant 1. -/
def sgn (σ : Equiv.Perm (Fin 9)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

theorem sgn_sq (σ : Equiv.Perm (Fin 9)) : sgn σ * sgn σ = 1 := by
  unfold sgn; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num

def signs (σ : Equiv.Perm (Fin 9)) : Fin 9 → ℝ := fun k => if k = 1 then sgn σ else 1

/-- The signed permutation matrix. -/
def signed (σ : Equiv.Perm (Fin 9)) : Matrix SpaceIndex SpaceIndex ℝ := (Matrix.diagonal (signs σ)).submatrix σ.symm id

theorem signed_apply (σ : Equiv.Perm (Fin 9)) (l k : Fin 9) : signed σ l k = if l = σ k then signs σ k else 0 := by
  unfold signed
  rw [Matrix.submatrix_apply, Matrix.diagonal_apply, id]
  by_cases h : l = σ k
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun h1 => h (by rw [← h1, Equiv.apply_symm_apply])]

theorem signed_orthogonal (σ : Equiv.Perm (Fin 9)) : (signed σ).transpose * signed σ = 1 := by
  unfold signed
  rw [Matrix.transpose_submatrix, Matrix.diagonal_transpose, Matrix.submatrix_mul_equiv, Matrix.diagonal_mul_diagonal]
  have : (fun i => signs σ i * signs σ i) = fun _ => (1 : ℝ) := by
    funext i; unfold signs; split_ifs
    · exact sgn_sq σ
    · norm_num
  rw [this, Matrix.diagonal_one, Matrix.submatrix_id_id]

theorem signed_det (σ : Equiv.Perm (Fin 9)) : (signed σ).det = 1 := by
  unfold signed
  rw [Matrix.det_permute, Matrix.det_diagonal, Equiv.Perm.sign_symm]
  have : ∏ i, signs σ i = sgn σ := by unfold signs; rw [Finset.prod_ite_eq' Finset.univ 1 fun _ => sgn σ]; simp
  rw [this]; exact sgn_sq σ

theorem turn_signed (σ : Equiv.Perm (Fin 9)) (x : Boson 2) (k : SpaceIndex) (C : ColorIndex 2) : turn (signed σ) x (k, C) = signs σ k * x (σ k, C) := by
  rw [turn_apply, Finset.sum_eq_single (σ k)]
  · rw [signed_apply, ite_eq_left rfl]
  · intro l _ hl; rw [signed_apply, ite_eq_right hl, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **For any two different axes some rotation of the group carries `|p 0 1|` to `|p a b|`.** -/
theorem exists_turn {a b : Fin 9} (hab : a ≠ b) : ∃ g : PairedRotationGroup, ∀ x : Boson 2, ‖Wave.p 0 1 (turn (space g) x)‖ = ‖Wave.p a b x‖ := by
  have hu : signed (perm a b) ∈ unitary (Matrix SpaceIndex SpaceIndex ℝ) := by
    have h1 := signed_orthogonal (perm a b)
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ⟨h1, mul_eq_one_comm.mp h1⟩
  obtain ⟨g, hg, hR⟩ := FCP.FullRotations.space_onto ⟨_, hu⟩ (signed_det _)
  refine ⟨⟨g, Subgroup.le_topologicalClosure _ hg⟩, fun x => ?_⟩
  have hs : space ⟨g, Subgroup.le_topologicalClosure _ hg⟩ = signed (perm a b) := congrArg Subtype.val hR
  rw [hs]
  set y : Boson 2 := turn (signed (perm a b)) x with hy
  have h0 : ∀ C : Fin 3, y (0, C) = x (a, C) := fun C => by
    have := turn_signed (perm a b) x 0 C
    rw [perm_zero hab] at this; rw [hy]; refine this.trans ?_; unfold signs; simp
  have h1 : ∀ C : Fin 3, y (1, C) = sgn (perm a b) * x (b, C) := fun C => by
    have := turn_signed (perm a b) x 1 C
    rw [perm_one] at this; rw [hy]; refine this.trans ?_; unfold signs; simp
  have e := sgn_sq (perm a b)
  have h2 : ‖Wave.p 0 1 y‖ ^ 2 = ‖Wave.p a b x‖ ^ 2 := by
    rw [Wave.p_sq, Wave.p_sq]
    have k0 : Wave.S y 0 0 = Wave.S x a a := by unfold Wave.S; exact Finset.sum_congr rfl fun C _ => by rw [h0]
    have k1 : Wave.S y 1 1 = Wave.S x b b := by
      unfold Wave.S; exact Finset.sum_congr rfl fun C _ => by rw [h1]; linear_combination (x (b, C) * x (b, C)) * e
    have k2 : Wave.S y 0 1 = sgn (perm a b) * Wave.S x a b := by
      unfold Wave.S; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun C _ => by rw [h0, h1]; ring
    rw [k0, k1, k2]; linear_combination (4 * Wave.S x a b ^ 2) * e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-! ### Norms. -/

/-- The function `h f`. A notation, because an abbreviation stops the unifier on the large fermion space. -/
local notation "hf[" a ", " b ", " m "]" => smoothMultiplier (Wave.h a b m) (h_smooth a b m)

theorem norm_eq_of_abs {u v : SmoothCore 2} (h : ∀ x, ‖u x‖ = ‖v x‖) : ‖coreToL2 u‖ = ‖coreToL2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [coreToL2_norm_sq, coreToL2_norm_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [h x])

theorem norm_le_of_abs {u v : SmoothCore 2} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖u x‖ ≤ c * ‖v x‖) : ‖coreToL2 u‖ ≤ c * ‖coreToL2 v‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, coreToL2_norm_sq, coreToL2_norm_sq, ← integral_const_mul]
  refine integral_mono (coreNormSq_integrable u) ((coreNormSq_integrable v).const_mul _) fun x => ?_
  change ‖u x‖ ^ 2 ≤ c ^ 2 * ‖v x‖ ^ 2
  rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2

theorem norm_sub_le_of_abs {u v w : SmoothCore 2} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖u x - v x‖ ≤ c * ‖w x‖) : ‖coreToL2 u - coreToL2 v‖ ≤ c * ‖coreToL2 w‖ := by
  rw [← map_sub]; exact norm_le_of_abs hc h

/-- For invariant `f` the norm of `h f` does not depend on the pair of axes. -/
theorem norm_pair {a b : Fin 9} (hab : a ≠ b) (m : ℕ) {f : SmoothCore 2} (hf : avg (coreToL2 f) = coreToL2 f) : ‖coreToL2 (hf[a, b, m] f)‖ = ‖coreToL2 (hf[0, 1, m] f)‖ := by
  obtain ⟨g, hg⟩ := exists_turn hab
  have h1 := congrArg norm (act_mul g (h_smooth 0 1 m) (fixed_all hf g))
  rw [show ‖act g (coreToL2 (hf[0, 1, m] f))‖ = ‖coreToL2 (hf[0, 1, m] f)‖ from pairedRotationL2_norm _ _] at h1
  rw [h1]
  refine norm_eq_of_abs fun x => ?_
  rw [smoothMultiplier_apply, smoothMultiplier_apply, norm_smul, norm_smul]
  unfold Wave.h; rw [norm_pow, norm_pow, hg x]

/-- **`h f` is not small.** -/
theorem lower (m : ℕ) {f : SmoothCore 2} (hf : avg (coreToL2 f) = coreToL2 f) {r : ℝ} (hr : 0 ≤ r) (h0 : ∀ x : Boson 2, ‖x‖ < r → f x = 0) :
    ((r ^ 2 / 9) ^ m) ^ 2 * ‖coreToL2 f‖ ^ 2 ≤ 81 * ‖coreToL2 (hf[0, 1, m] f)‖ ^ 2 := by
  let s := (Finset.univ : Finset (Fin 9 × Fin 9)).filter fun q => q.1 ≠ q.2
  have h1 : ∑ q ∈ s, ‖coreToL2 (hf[q.1, q.2, m] f)‖ ^ 2 = 72 * ‖coreToL2 (hf[0, 1, m] f)‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun q hq => by rw [norm_pair (Finset.mem_filter.mp hq).2 m hf], Finset.sum_const, nsmul_eq_mul, show s.card = 72 by decide]; norm_num
  have h2 : ((r ^ 2 / 9) ^ m) ^ 2 * ‖coreToL2 f‖ ^ 2 ≤ ∑ q ∈ s, ‖coreToL2 (hf[q.1, q.2, m] f)‖ ^ 2 := by
    simp only [coreToL2_norm_sq]
    rw [← integral_finsetSum _ fun q _ => coreNormSq_integrable _, ← integral_const_mul]
    refine integral_mono ((coreNormSq_integrable f).const_mul _) (integrable_finsetSum _ fun q _ => coreNormSq_integrable _) fun x => ?_
    change ((r ^ 2 / 9) ^ m) ^ 2 * ‖f x‖ ^ 2 ≤ ∑ q ∈ s, ‖Wave.h q.1 q.2 m x • f x‖ ^ 2
    simp only [norm_smul, mul_pow, ← Finset.sum_mul]
    by_cases hx : ‖x‖ < r
    · rw [h0 x hx, norm_zero]; simp
    · refine mul_le_mul_of_nonneg_right (le_trans ?_ (Wave.sum_lower m x)) (sq_nonneg _)
      rw [← pow_mul, mul_comm m 2, pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have := pow_le_pow_left₀ hr (not_lt.mp hx) 4
      rw [div_pow]; rw [show (r ^ 2) ^ 2 = r ^ 4 by ring]; norm_num; linarith
  rw [h1] at h2
  exact h2.trans (by nlinarith [sq_nonneg ‖coreToL2 (hf[0, 1, m] f)‖])

/-! ### One charge. -/

/-- The error of a charge on a product, at one point. -/
theorem charge_error (α : SpinIndex) {g : Boson 2 → ℂ} (hg : Smooth g) (f : SmoothCore 2) (x : Boson 2) {D : ℝ} (hD : ∀ q, ‖fderiv ℝ g x (EuclideanSpace.single q 1)‖ ≤ D) :
    ‖(M).charge α (smoothMultiplier g hg f) x - smoothMultiplier g hg ((M).charge α f) x‖ ≤ 8 * D * ‖f x‖ := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD (0, (0 : Fin 3)))
  let ξ : Boson 2 := WithLp.toLp 2 fun q => (fderiv ℝ g x (EuclideanSpace.single q 1)).re
  let η : Boson 2 := WithLp.toLp 2 fun q => (fderiv ℝ g x (EuclideanSpace.single q 1)).im
  have e : (M).charge α (smoothMultiplier g hg f) x - smoothMultiplier g hg ((M).charge α f) x =
      (-Complex.I) • (M).principalSymbol (Pi.single α 1) ξ (f x) + (M).principalSymbol (Pi.single α 1) η (f x) := by
    rw [(M).charge_multiplier α g hg f x, smoothMultiplier_apply, add_sub_cancel_left, (M).principalSymbol_basis_apply, (M).principalSymbol_basis_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [smul_smul, ← add_smul]; congr 1
    have h1 : fderiv ℝ g x (EuclideanSpace.single (i, A) 1) = (ξ (i, A) : ℂ) + (η (i, A) : ℂ) * Complex.I := (Complex.re_add_im _).symm
    rw [h1]; push_cast
    linear_combination (-((M).gamma i α β : ℂ) * (η (i, A) : ℂ)) * Complex.I_mul_I
  have size : ∀ ζ : Boson 2, (∀ q, |ζ q| ≤ D) → ‖(M).principalSymbol (Pi.single α 1) ζ (f x)‖ ≤ 4 * D * ‖f x‖ := fun ζ hζ => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [(M).principalSymbol_unit_norm_sq _ (basisSpinor_unit α)]
    have h1 : ‖ζ‖ ^ 2 ≤ 27 * D ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc _ ≤ ∑ _q : SpaceIndex × ColorIndex 2, D ^ 2 := Finset.sum_le_sum fun q _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hζ q) 2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, show (Finset.univ : Finset (SpaceIndex × ColorIndex 2)).card = 27 by decide]; norm_num
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [sq_nonneg D]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h1 := size ξ fun q => (Complex.abs_re_le_norm _).trans (hD q)
  have h2 := size η fun q => (Complex.abs_im_le_norm _).trans (hD q)
  linarith

/-- A charge does not enlarge the support. -/
theorem charge_zero (α : SpinIndex) {f : SmoothCore 2} {x : Boson 2} (h : ∀ᶠ y in nhds x, f y = 0) : (M).charge α f x = 0 := by
  have h1 : ∀ (i : SpaceIndex) (A : ColorIndex 2), coordinateDerivative i A f x = 0 := fun i A => by
    rw [coordinateDerivative_apply]
    have : (f : Boson 2 → Fermion 2) =ᶠ[nhds x] fun _ => 0 := h
    rw [this.fderiv_eq]; simp
  rw [(M).charge_apply]; simp only [h1, h.self_of_nhds, map_zero, smul_zero, Finset.sum_const_zero, add_zero]

theorem ne01 : (0 : Fin 9) ≠ 1 := by decide

theorem deriv_bound (m : ℕ) {x : Boson 2} {R : ℝ} (hR : 0 < R) (hx : ‖x‖ ≤ R) (q : SpaceIndex × ColorIndex 2) : ‖fderiv ℝ (Wave.h 0 1 m : Boson 2 → ℂ) x (EuclideanSpace.single q 1)‖ ≤ 2 * m * (R ^ 2) ^ m / R :=
  Wave.h_deriv_le ne01 m (x := x) hR hx q

theorem size_bound (m : ℕ) {x : Boson 2} {R : ℝ} (hx : ‖x‖ ≤ R) : ‖Wave.h 0 1 m x‖ ≤ (R ^ 2) ^ m := Wave.h_le ne01 m hx

/-- The error in the norm, for any multiplier and `f` supported in the ball of radius `R`. -/
theorem charge_norm_of (α : SpinIndex) {g : Boson 2 → ℂ} (hg : Smooth g) (f : SmoothCore 2) {R D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x : Boson 2, ‖x‖ ≤ R → ∀ q, ‖fderiv ℝ g x (EuclideanSpace.single q 1)‖ ≤ D) (h0 : ∀ x : Boson 2, R < ‖x‖ → f x = 0) :
    ‖coreToL2 ((M).charge α (smoothMultiplier g hg f)) - coreToL2 (smoothMultiplier g hg ((M).charge α f))‖ ≤ 8 * D * ‖coreToL2 f‖ := by
  refine norm_sub_le_of_abs (by positivity) fun x => ?_
  by_cases hx : ‖x‖ ≤ R
  · exact charge_error α hg f x (hD x hx)
  · have h1 : ∀ᶠ y in nhds x, f y = 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hx)] with y hy using h0 y hy
    have h2 : ∀ᶠ y in nhds x, smoothMultiplier g hg f y = 0 := h1.mono fun y hy => by rw [smoothMultiplier_apply, hy, smul_zero]
    rw [charge_zero α h2, smoothMultiplier_apply, charge_zero α h1, h1.self_of_nhds, smul_zero, sub_zero, norm_zero, mul_zero]

/-- Multiplication by a bounded function. -/
theorem mul_norm_of {g : Boson 2 → ℂ} (hg : Smooth g) (f : SmoothCore 2) {R D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x : Boson 2, ‖x‖ ≤ R → ‖g x‖ ≤ D) (h0 : ∀ x : Boson 2, R < ‖x‖ → f x = 0) : ‖coreToL2 (smoothMultiplier g hg f)‖ ≤ D * ‖coreToL2 f‖ := by
  refine norm_le_of_abs hD0 fun x => ?_
  rw [smoothMultiplier_apply, norm_smul]
  by_cases hx : ‖x‖ ≤ R
  · exact mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg _)
  · rw [h0 x (not_le.mp hx), norm_zero, mul_zero, mul_zero]

/-- The same for a difference `s - c f`. -/
theorem mul_sub_of {g : Boson 2 → ℂ} (hg : Smooth g) (s f : SmoothCore 2) (c : ℂ) {R D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x : Boson 2, ‖x‖ ≤ R → ‖g x‖ ≤ D) (hs : ∀ x : Boson 2, R < ‖x‖ → s x = 0) (hf : ∀ x : Boson 2, R < ‖x‖ → f x = 0) :
    ‖coreToL2 (smoothMultiplier g hg s) - c • coreToL2 (smoothMultiplier g hg f)‖ ≤ D * ‖coreToL2 s - c • coreToL2 f‖ := by
  have h := mul_norm_of hg (s - c • f) hD0 hD fun x hx => by
    change s x - c • f x = 0
    rw [hs x hx, hf x hx, smul_zero, sub_zero]
  rw [map_sub, map_smul, map_sub, map_sub, map_smul, map_smul] at h
  exact h

/-- Support of `Q f` in a closed ball. -/
theorem charge_support (α : SpinIndex) {f : SmoothCore 2} {R : ℝ} (h : ∀ x : Boson 2, R < ‖x‖ → f x = 0) : ∀ x : Boson 2, R < ‖x‖ → (M).charge α f x = 0 := fun x hx =>
  charge_zero α (by filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy using h y hy)

/-- **One charge applied to `h f`:** the error is smaller by one power of the distance. -/
theorem charge_norm (α : SpinIndex) (m : ℕ) (f : SmoothCore 2) {R : ℝ} (hR : 0 < R) (h0 : ∀ x : Boson 2, R < ‖x‖ → f x = 0) :
    ‖coreToL2 ((M).charge α (hf[0, 1, m] f)) - coreToL2 (hf[0, 1, m] ((M).charge α f))‖ ≤ 8 * (2 * m * (R ^ 2) ^ m / R) * ‖coreToL2 f‖ :=
  charge_norm_of α (h_smooth 0 1 m) f (by positivity) (fun _ hx => deriv_bound m hR hx) h0

theorem mul_sub (m : ℕ) (s f : SmoothCore 2) (c : ℂ) {R : ℝ} (hs : ∀ x : Boson 2, R < ‖x‖ → s x = 0) (hf : ∀ x : Boson 2, R < ‖x‖ → f x = 0) :
    ‖coreToL2 (hf[0, 1, m] s) - c • coreToL2 (hf[0, 1, m] f)‖ ≤ (R ^ 2) ^ m * ‖coreToL2 s - c • coreToL2 f‖ :=
  mul_sub_of (h_smooth 0 1 m) s f c (by positivity) (fun _ hx => size_bound m hx) hs hf

#print axioms exists_turn
#print axioms lower
#print axioms charge_norm
#print axioms mul_sub
end
end FCP.Estimate
