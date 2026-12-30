import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD61SmoothColumnAllAngles
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68BReciprocalMassCompression

/-! LOCAL CANDIDATE, not qualified. **Averages over the direction of an axis, for a covariant column, without an integral over the sphere.**

`y n X = Σ_A (Σ_k n_k X_kA)² / ‖X‖²`. Let `η` be a covariant smooth column, `f_v = Σ v_a η_a`, and `g` a bounded radial weight. Then for every `n ∈ ℝ⁹`
`∫ g (y n)^k ‖f_v‖² = |n|^{2k} ∫ g (y e₈)^k ‖f_v‖²` (`direction`): the half turns that keep the axis 8 make the observation scalar in the spin label (HBD68B), and turns in the planes `(i,8)` move the axis.
This holds for each fixed `v`; the density `‖f_v‖²` itself is not invariant. Finite signed sums over directions then give the first three moments (`first`, `second`, `third`):
`9, 99, 1287 ×` the axis moment are the integrals of `1`, `1 + 2 tr Γ²`, `1 + 6 tr Γ² + 8 tr Γ³`, with `Γ = X Xᵀ/‖X‖²`. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.AxisAverage
noncomputable section
open MeasureTheory Finset OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18F FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD45 FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD68B
open private planeProjection rotation_trig from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD45OrbitalFiniteTurns

/-! ### Weighted squares of core functions. -/

/-- `∫ φ ‖f‖²`. -/
def J {N : ℕ} (φ : Boson N → ℝ) (f : SmoothCore N) : ℝ := ∫ X, φ X * ‖f X‖ ^ 2

theorem J_integrable {N : ℕ} {φ : Boson N → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ X, |φ X| ≤ B) (f : SmoothCore N) : Integrable fun X => φ X * ‖f X‖ ^ 2 :=
  (coreNormSq_integrable f).bdd_mul hφ.aestronglyMeasurable (Filter.Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hB X)

/-- Multiplication by a bounded measurable function, into the Hilbert space. -/
theorem mult_memLp {N : ℕ} {ψ : Boson N → ℝ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ X, |ψ X| ≤ B) (f : SmoothCore N) : MemLp (fun X => (ψ X : ℂ) • f X) 2 (volume : Measure (Boson N)) := by
  have h : MemLp (fun X => f X) 2 (volume : Measure (Boson N)) := f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  refine (h.const_smul (B : ℂ)).of_le ((Complex.measurable_ofReal.comp hψ).aestronglyMeasurable.smul f.continuous.aestronglyMeasurable) (Filter.Eventually.of_forall fun X => ?_)
  rw [Pi.smul_apply, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hB X).trans (le_abs_self B)) (norm_nonneg _)

def mult {N : ℕ} {ψ : Boson N → ℝ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ X, |ψ X| ≤ B) : SmoothCore N →ₗ[ℂ] Lp (Fermion N) 2 (volume : Measure (Boson N)) where
  toFun f := (mult_memLp hψ hB f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun X => smul_add _ (f X) (g X))
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun X => smul_comm _ c (f X))

theorem mult_norm {N : ℕ} {ψ : Boson N → ℝ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ X, |ψ X| ≤ B) (f : SmoothCore N) : ‖mult hψ hB f‖ ^ 2 = J (fun X => ψ X ^ 2) f := by
  have h : ‖mult hψ hB f‖ ^ 2 = ∫ X, ‖mult hψ hB f X‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    simp only [inner_self_eq_norm_sq]
  rw [h, J]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (mult_memLp hψ hB f)] with X hX
  rw [show mult hψ hB f X = (ψ X : ℂ) • f X from hX, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Turns. -/

/-- The turn of a weight. -/
theorem J_turn (φ : Boson 2 → ℝ) (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) : J (fun X => φ (orbitalPlaneIsometry i t X)) (pairedPlaneCoreAction i t f) = J φ f := by
  let R := orbitalPlaneIsometry i t
  let g (Y : Boson 2) : ℝ := φ Y * ‖f Y‖ ^ 2
  have h : (fun X : Boson 2 => φ (R X) * ‖pairedPlaneCoreAction i t f X‖ ^ 2) = fun X => g (R X) := funext fun X => by
    rw [pairedPlaneCoreAction_apply, LinearIsometryEquiv.norm_map]
  unfold J
  rw [h]
  exact R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding g

/-- A combination of the entries of a column. -/
def comb (η : SpinIndex → SmoothCore 2) (v : SpinIndex → ℂ) : SmoothCore 2 := ∑ a, v a • η a

variable {η : SpinIndex → SmoothCore 2} (hc : PairedSmoothColumnIntertwines η)
include hc

theorem column_turn (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (a : SpinIndex) : pairedPlaneCoreAction i t (η a) = comb η fun b => (realSpinPlaneRotation pairedAlgebraData i t b a : ℂ) := by
  refine DFunLike.ext _ _ fun X => ?_
  rw [pairedPlaneCoreAction_apply]
  refine (FCP.BFSSP3AuxHardyG18HBD61.pairedPlaneColumn_pointwise η hc ⟨i, hi⟩ t a X).trans ?_
  unfold comb momentColumn
  rw [_root_.sum_apply]; rfl

/-- The turn acts on the coefficients. -/
theorem comb_turn (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (v : SpinIndex → ℂ) : pairedPlaneCoreAction i t (comb η v) = comb η fun b => ∑ a, (realSpinPlaneRotation pairedAlgebraData i t b a : ℂ) * v a := by
  have h : pairedPlaneCoreAction i t (comb η v) = ∑ a, v a • comb η fun b => (realSpinPlaneRotation pairedAlgebraData i t b a : ℂ) := by
    unfold comb
    rw [map_sum]
    exact sum_congr rfl fun a _ => by rw [map_smul, column_turn hc i hi t a]; rfl
  rw [h]; unfold comb
  simp_rw [smul_sum, smul_smul, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => congrArg (· • η b) (mul_comm _ _)
omit hc

/-- A real orthogonal matrix keeps the square sum of complex coefficients. -/
theorem orth_norm (A : Matrix SpinIndex SpinIndex ℝ) (hA : A.transpose * A = 1) (v : SpinIndex → ℂ) : ∑ b, ‖∑ a, (A b a : ℂ) * v a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  have e : ∀ u : SpinIndex → ℂ, ((∑ b, ‖u b‖ ^ 2 : ℝ) : ℂ) = ∑ b, star (u b) * u b := fun u => by
    push_cast; exact sum_congr rfl fun b _ => by rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
  apply Complex.ofReal_injective
  rw [e, e]
  have h : ∀ b, star (∑ a, (A b a : ℂ) * v a) * ∑ a, (A b a : ℂ) * v a = ∑ a, ∑ c, ((A.transpose a b * A b c : ℝ) : ℂ) * (star (v a) * v c) := fun b => by
    rw [star_sum, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Matrix.transpose_apply]; push_cast; ring
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have k : ∀ c, ∑ b, ((A.transpose a b * A b c : ℝ) : ℂ) * (star (v a) * v c) = if a = c then star (v a) * v c else 0 := fun c => by
    rw [← sum_mul, ← Complex.ofReal_sum, ← Matrix.mul_apply, hA, Matrix.one_apply]; split_ifs <;> simp
  simp_rw [k]; simp

/-! ### The axis variable. -/

/-- `Σ_A (Σ_k n_k X_kA)²`. -/
def s (n : Fin 9 → ℝ) (X : Boson 2) : ℝ := ∑ A : ColorIndex 2, (∑ k : SpaceIndex, n k * X (k, A)) ^ 2
/-- The share of the direction `n`; zero at the origin. -/
def y (n : Fin 9 → ℝ) (X : Boson 2) : ℝ := s n X / ‖X‖ ^ 2
/-- The direction 8. -/
def e8 : Fin 9 → ℝ := fun k => if k = 8 then 1 else 0

theorem s_nonneg (n : Fin 9 → ℝ) (X : Boson 2) : 0 ≤ s n X := sum_nonneg fun _ _ => sq_nonneg _
theorem y_nonneg (n : Fin 9 → ℝ) (X : Boson 2) : 0 ≤ y n X := div_nonneg (s_nonneg n X) (sq_nonneg _)

theorem norm_eq (X : Boson 2) : ‖X‖ ^ 2 = ∑ k : SpaceIndex, ∑ A : ColorIndex 2, X (k, A) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]; simp only [Real.norm_eq_abs, sq_abs]

theorem s_le (n : Fin 9 → ℝ) (X : Boson 2) : s n X ≤ (∑ k, n k ^ 2) * ‖X‖ ^ 2 := by
  rw [norm_eq, sum_comm, mul_sum]
  exact sum_le_sum fun A _ => sum_mul_sq_le_sq_mul_sq _ _ _

theorem y_le (n : Fin 9 → ℝ) (X : Boson 2) : y n X ≤ ∑ k, n k ^ 2 := by
  unfold y
  rcases (sq_nonneg ‖X‖).eq_or_lt with h | h
  · rw [← h, div_zero]; exact sum_nonneg fun _ _ => sq_nonneg _
  · rw [div_le_iff₀ h]; exact s_le n X

theorem s_measurable (n : Fin 9 → ℝ) : Measurable (s n) := by
  have h : ∀ (k : SpaceIndex) (A : ColorIndex 2), Measurable fun X : Boson 2 => X (k, A) := fun k A => (PiLp.continuous_apply 2 (fun _ : SpaceIndex × ColorIndex 2 => ℝ) (k, A)).measurable
  unfold s
  exact measurable_sum _ fun A _ => (measurable_sum _ fun k _ => (h k A).const_mul (n k)).pow_const 2

theorem y_measurable (n : Fin 9 → ℝ) : Measurable (y n) := (s_measurable n).div (continuous_norm.pow 2).measurable

theorem s_e8 (X : Boson 2) : s e8 X = ∑ A : ColorIndex 2, X (8, A) ^ 2 := by
  unfold s e8; exact sum_congr rfl fun A _ => by simp

/-- The turn of a direction. -/
def tn (i : SpaceIndex) (t : ℝ) (n : Fin 9 → ℝ) (l : Fin 9) : ℝ := ∑ k, realSpatialPlaneRotation i t l k * n k

theorem s_turn (i : SpaceIndex) (t : ℝ) (n : Fin 9 → ℝ) (X : Boson 2) : s n (orbitalPlaneIsometry i t X) = s (tn i t n) X := by
  unfold s tn
  refine sum_congr rfl fun A _ => congrArg (· ^ 2) ?_
  simp_rw [orbitalPlaneIsometry_apply, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring

theorem y_turn (i : SpaceIndex) (t : ℝ) (n : Fin 9 → ℝ) (X : Boson 2) : y n (orbitalPlaneIsometry i t X) = y (tn i t n) X := by
  unfold y; rw [s_turn, LinearIsometryEquiv.norm_map]

theorem tn_formula (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (n : Fin 9 → ℝ) (l : Fin 9) : tn i t n l = if l = i then Real.cos t * n i + Real.sin t * n 8 else if l = 8 then Real.cos t * n 8 - Real.sin t * n i else n l := by
  have h1 : ∀ (a b : Fin 9), ∑ k, Matrix.single a b (1 : ℝ) l k * n k = if l = a then n b else 0 := fun a b => by
    by_cases h : a = l
    · subst h; simp [Matrix.single_apply]
    · simp [h, Ne.symm h]
  unfold tn
  rw [rotation_trig i hi]
  unfold planeProjection realSpatialPlaneGenerator
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, h1]
  have h2 : ∑ k, (1 : Matrix (Fin 9) (Fin 9) ℝ) l k * n k = n l := by simp [Matrix.one_apply]
  rw [h2]
  by_cases h : l = i
  · subst h; simp [hi]
  · by_cases h8 : l = 8
    · subst h8; simp [h]; ring
    · simp [h, h8]

/-- Every direction comes from a multiple of `e₈` by turns in the planes `(i,8)`. -/
theorem reach (P : (Fin 9 → ℝ) → Prop) (h0 : ∀ r : ℝ, P fun k => r * e8 k) (hP : ∀ i : Fin 9, i ≠ 8 → ∀ t n, P n → P (tn i t n)) (n : Fin 9 → ℝ) : P n := by
  have key : ∀ A : Finset (Fin 9), 8 ∉ A → ∀ n : Fin 9 → ℝ, (∀ k, k ∉ A → k ≠ 8 → n k = 0) → P n := fun A => by
    induction A using Finset.induction_on with
    | empty =>
      intro _ n h
      have e : n = fun k => n 8 * e8 k := funext fun k => by
        unfold e8
        by_cases hk : k = 8
        · subst hk; simp
        · rw [h k (notMem_empty k) hk, ite_eq_right hk, mul_zero]
      rw [e]; exact h0 _
    | insert i A hiA ih =>
      intro h8 n h
      have hi : i ≠ 8 := fun e => h8 (by rw [← e]; exact mem_insert_self _ _)
      -- `n = turn of m` with `m i = 0`, `m 8 = r`
      let z : ℂ := ⟨n 8, n i⟩
      have hz : ‖z‖ * Real.cos z.arg = n 8 ∧ ‖z‖ * Real.sin z.arg = n i := ⟨Complex.norm_mul_cos_arg z, Complex.norm_mul_sin_arg z⟩
      let m : Fin 9 → ℝ := fun k => if k = i then 0 else if k = 8 then ‖z‖ else n k
      have e : n = tn i z.arg m := funext fun l => by
        rw [tn_formula i hi]
        by_cases hl : l = i
        · subst hl; rw [ite_eq_left rfl]; simp only [m, ite_true, hi.symm, ite_false]; linarith [hz.2]
        · by_cases hl8 : l = 8
          · subst hl8; rw [ite_eq_right hl, ite_eq_left rfl]; simp only [m, ite_true, hi.symm, ite_false]; linarith [hz.1]
          · simp only [m, hl, hl8, ite_false]
      rw [e]
      refine hP i hi _ _ (ih (fun h => h8 (mem_insert_of_mem h)) m fun k hk hk8 => ?_)
      by_cases hki : k = i
      · simp only [m, hki, ite_true]
      · simp only [m, hki, hk8, ite_false]
        exact h k (fun h' => (mem_insert.mp h').elim hki hk) hk8
  exact key (univ.erase 8) (notMem_erase _ _) n fun k hk hk8 => absurd (mem_erase.mpr ⟨hk8, mem_univ _⟩) hk

/-! ### Compression and transport. -/

theorem s_scale (r : ℝ) (n : Fin 9 → ℝ) (X : Boson 2) : s (fun k => r * n k) X = r ^ 2 * s n X := by
  unfold s; rw [mul_sum]
  exact sum_congr rfl fun A _ => by rw [← mul_pow, mul_sum]; exact congrArg (· ^ 2) (sum_congr rfl fun k _ => mul_assoc _ _ _)

theorem y_scale (r : ℝ) (n : Fin 9 → ℝ) (X : Boson 2) : y (fun k => r * n k) X = r ^ 2 * y n X := by unfold y; rw [s_scale, mul_div_assoc]

theorem tn_norm (i : SpaceIndex) (t : ℝ) (n : Fin 9 → ℝ) : ∑ l, tn i t n l ^ 2 = ∑ k, n k ^ 2 := by
  let A := realSpatialPlaneRotation i t
  have h : A.transpose * A = 1 := (realSpatialPlaneRotation_orthogonal i t).1
  have e : ∀ l, tn i t n l = (A.mulVec n) l := fun l => rfl
  have k : dotProduct (A.mulVec n) (A.mulVec n) = dotProduct n n := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  simp_rw [e, pow_two]; exact k

theorem half_axis (i : SpaceIndex) (hi : i ≠ 8) (X : Boson 2) : y e8 (orbitalPlaneIsometry i Real.pi X) = y e8 X := by
  have h : tn i Real.pi e8 = fun k => (-1) * e8 k := funext fun l => by
    rw [tn_formula i hi]; unfold e8
    by_cases h : l = i
    · subst h; simp [hi]
    · by_cases h8 : l = 8
      · subst h8; simp [h, hi]
      · simp [h, h8]
  rw [y_turn, h, y_scale]; ring

/-- A bounded, nonnegative, measurable weight that every isometry keeps. -/
structure Radial (g : Boson 2 → ℝ) (B : ℝ) : Prop where
  meas : Measurable g
  pos : ∀ X, 0 ≤ g X
  le : ∀ X, g X ≤ B
  inv : ∀ (R : Boson 2 ≃ₗᵢ[ℝ] Boson 2) X, g (R X) = g X

variable {g : Boson 2 → ℝ} {B : ℝ} (hg : Radial g B)

/-- `g (y n)^k`. -/
def φ (g : Boson 2 → ℝ) (n : Fin 9 → ℝ) (k : ℕ) (X : Boson 2) : ℝ := g X * y n X ^ k

include hg
theorem φ_meas (n : Fin 9 → ℝ) (k : ℕ) : Measurable (φ g n k) := hg.meas.mul ((y_measurable n).pow_const k)
theorem φ_nonneg (n : Fin 9 → ℝ) (k : ℕ) (X : Boson 2) : 0 ≤ φ g n k X := mul_nonneg (hg.pos X) (pow_nonneg (y_nonneg n X) k)
theorem φ_le (n : Fin 9 → ℝ) (k : ℕ) (X : Boson 2) : φ g n k X ≤ B * (∑ l, n l ^ 2) ^ k :=
  mul_le_mul (hg.le X) (pow_le_pow_left₀ (y_nonneg n X) (y_le n X) k) (pow_nonneg (y_nonneg n X) k) ((hg.pos X).trans (hg.le X))

include hc
/-- **The axis observation is scalar in the spin label** (HBD68B). -/
theorem compression (k : ℕ) (v : SpinIndex → ℂ) : J (φ g e8 k) (comb η v) = (∑ a, ‖v a‖ ^ 2) * J (φ g e8 k) (η 0) := by
  have hψ : Measurable fun X => √(φ g e8 k X) := (φ_meas hg e8 k).sqrt
  have hB : ∀ X, |√(φ g e8 k X)| ≤ √(B * (∑ l, e8 l ^ 2) ^ k) := fun X => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (φ_le hg e8 k X)
  have hL : ∀ f, ‖mult hψ hB f‖ ^ 2 = J (φ g e8 k) f := fun f => (mult_norm hψ hB f).trans (congrArg (fun ψ => J ψ f) (funext fun X => Real.sq_sqrt (φ_nonneg hg e8 k X)))
  have h := column_norm_sq_of_half_turns pairedAlgebraData (mult hψ hB) (fun i => (pairedPlaneCoreAction i Real.pi).toLinearMap) η (fun i hi f => ?_) (fun i hi a => ?_) v 0
  · rw [hL, hL] at h; exact h
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hL, hL, ← J_turn (φ g e8 k) i Real.pi f]
    refine congrArg (fun ψ => J ψ (pairedPlaneCoreAction i Real.pi f)) (funext fun X => ?_)
    unfold φ; rw [hg.inv, half_axis i hi]
  · refine (column_turn hc i hi Real.pi a).trans ?_
    unfold comb
    exact sum_congr rfl fun b _ => congrArg (· • η b) (congrFun (congrFun (FCP.BFSSP3AuxHardyG18HBD44.realSpinPlaneRotation_pi_map pairedAlgebraData i hi) b) a)

/-- **Every direction has the axis value**, for each coefficient vector. -/
theorem direction (k : ℕ) (v : SpinIndex → ℂ) (n : Fin 9 → ℝ) : J (φ g n k) (comb η v) = (∑ l, n l ^ 2) ^ k * J (φ g e8 k) (comb η v) := by
  rw [compression hc hg]
  refine reach (fun n => ∀ v, J (φ g n k) (comb η v) = (∑ l, n l ^ 2) ^ k * ((∑ a, ‖v a‖ ^ 2) * J (φ g e8 k) (η 0))) (fun r v => ?_) (fun i hi t n h v => ?_) n v
  · have e : φ g (fun l => r * e8 l) k = fun X => (r ^ 2) ^ k * φ g e8 k X := funext fun X => by unfold φ; rw [y_scale, mul_pow]; ring
    have e2 : ∑ l, (r * e8 l) ^ 2 = r ^ 2 := by unfold e8; simp
    rw [e, e2, ← compression hc hg]
    unfold J; rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun X => mul_assoc _ _ _)
  · let A := realSpinPlaneRotation pairedAlgebraData i t
    have hA : A.transpose * A = 1 ∧ A * A.transpose = 1 := realSpinPlaneRotation_orthogonal pairedAlgebraData i t
    let u : SpinIndex → ℂ := fun a => ∑ b, (A.transpose a b : ℂ) * v b
    have hu : (fun b => ∑ a, (A b a : ℂ) * u a) = v := funext fun b => by
      simp only [u, mul_sum]
      rw [sum_comm]
      have k1 : ∀ c, ∑ a, (A b a : ℂ) * ((A.transpose a c : ℂ) * v c) = if b = c then v c else 0 := fun c => by
        simp_rw [← mul_assoc]
        rw [← sum_mul]
        have k2 : ∑ a, (A b a : ℂ) * (A.transpose a c : ℂ) = ((A * A.transpose) b c : ℝ) := by rw [Matrix.mul_apply]; push_cast; rfl
        rw [k2, hA.2, Matrix.one_apply]; split_ifs <;> simp
      simp_rw [k1]; simp
    have hn : ∑ a, ‖u a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := orth_norm A.transpose (by rw [Matrix.transpose_transpose]; exact hA.2) v
    have h1 : pairedPlaneCoreAction i t (comb η u) = comb η v := (comb_turn hc i hi t u).trans (congrArg (comb η) hu)
    have h2 : (fun X => φ g n k (orbitalPlaneIsometry i t X)) = φ g (tn i t n) k := funext fun X => by unfold φ; rw [hg.inv, y_turn]
    have h3 := J_turn (φ g n k) i t (comb η u)
    rw [h1, h2, h u, hn] at h3
    rw [h3, tn_norm]
omit hc hg

/-! ### Finite averages. -/

/-- The normalized Gram matrix of the nine rows. -/
def Γ (X : Boson 2) (i j : Fin 9) : ℝ := ∑ A : ColorIndex 2, X (i, A) / ‖X‖ * (X (j, A) / ‖X‖)

/-- `Σ n_i n_j G_ij`. -/
def qf (G : Fin 9 → Fin 9 → ℝ) (n : Fin 9 → ℝ) : ℝ := ∑ i, ∑ j, n i * n j * G i j

theorem y_qf (n : Fin 9 → ℝ) (X : Boson 2) : y n X = qf (Γ X) n := by
  have e : ∀ A : ColorIndex 2, (∑ k : SpaceIndex, n k * X (k, A)) ^ 2 / ‖X‖ ^ 2 = ∑ i, ∑ j, n i * n j * (X (i, A) / ‖X‖ * (X (j, A) / ‖X‖)) := fun A => by
    rw [pow_two, sum_mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]; exact sum_congr rfl fun j _ => by rw [div_mul_div_comm, ← pow_two, mul_div_assoc']; congr 1; ring
  unfold y s qf Γ
  rw [sum_div]
  simp_rw [e, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem Γ_symm (X : Boson 2) (i j : Fin 9) : Γ X i j = Γ X j i := sum_congr rfl fun _ _ => mul_comm _ _

/-- The identity matrix. -/
def δ (i j : Fin 9) : ℝ := if i = j then 1 else 0
theorem δ_symm (i j : Fin 9) : δ i j = δ j i := by unfold δ; simp only [eq_comm]
theorem qf_δ (n : Fin 9 → ℝ) : qf δ n = ∑ l, n l ^ 2 := by unfold qf δ; exact sum_congr rfl fun i _ => by simp [pow_two]

/-- `e_i + ε e_j + ε' e_k`. -/
def dir (i j k : Fin 9) (ε ε' : ℝ) (l : Fin 9) : ℝ := δ l i + ε * δ l j + ε' * δ l k

theorem qf_dir {G : Fin 9 → Fin 9 → ℝ} (hG : ∀ i j, G i j = G j i) (i j k : Fin 9) (ε ε' : ℝ) :
    qf G (dir i j k ε ε') = G i i + ε ^ 2 * G j j + ε' ^ 2 * G k k + 2 * ε * G i j + 2 * ε' * G i k + 2 * ε * ε' * G j k := by
  have h : ∀ (a : Fin 9) (u : Fin 9 → ℝ), ∑ l, δ l a * u l = u a := fun a u => by unfold δ; simp
  have h1 : ∀ u : Fin 9 → ℝ, ∑ l, dir i j k ε ε' l * u l = u i + ε * u j + ε' * u k := fun u => by
    unfold dir; simp_rw [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, h]
  have h2 : qf G (dir i j k ε ε') = ∑ a, dir i j k ε ε' a * ∑ b, dir i j k ε ε' b * G a b := by
    unfold qf; exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => mul_assoc _ _ _
  simp_rw [h2, h1]
  rw [hG j i, hG k i, hG k j]; ring

/-- The cubic invariant at three labels. -/
def T3 (G : Fin 9 → Fin 9 → ℝ) (i j k : Fin 9) : ℝ := G i i * G j j * G k k + 2 * (G i i * G j k ^ 2 + G j j * G i k ^ 2 + G k k * G i j ^ 2) + 8 * (G i j * G j k * G k i)
/-- The same at the identity matrix, over the integers. -/
def T3i (i j k : Fin 9) : ℤ := 1 + 2 * ((if j = k then 1 else 0) + (if i = k then 1 else 0) + (if i = j then 1 else 0)) + 8 * (if i = j ∧ j = k then 1 else 0)
theorem T3i_sum : ∑ i, ∑ j, ∑ k, T3i i j k = 1287 := by decide +kernel
/-- The quadratic invariant at two labels. -/
def T2 (G : Fin 9 → Fin 9 → ℝ) (i j : Fin 9) : ℝ := G i i * G j j + 2 * G i j ^ 2

def T2i (i j : Fin 9) : ℤ := 1 + 2 * if i = j then 1 else 0
theorem T2i_sum : ∑ i, ∑ j, T2i i j = 99 := by decide +kernel

theorem polar3 {G : Fin 9 → Fin 9 → ℝ} (hG : ∀ i j, G i j = G j i) (i j k : Fin 9) :
    T3 G i j k = 1 / 24 * (qf G (dir i j k 1 1) ^ 3 + qf G (dir i j k 1 (-1)) ^ 3 + qf G (dir i j k (-1) 1) ^ 3 + qf G (dir i j k (-1) (-1)) ^ 3) + (-1 / 12) * (qf G (dir i j k 1 0) ^ 3 + qf G (dir i j k (-1) 0) ^ 3) +
      (-1 / 12) * (qf G (dir i j k 0 1) ^ 3 + qf G (dir i j k 0 (-1)) ^ 3) + (-1 / 12) * (qf G (dir j k i 1 0) ^ 3 + qf G (dir j k i (-1) 0) ^ 3) + 1 / 6 * (qf G (dir i j k 0 0) ^ 3 + qf G (dir j k i 0 0) ^ 3 + qf G (dir k i j 0 0) ^ 3) := by
  simp only [qf_dir hG]; unfold T3; rw [hG k i]; ring

theorem polar2 {G : Fin 9 → Fin 9 → ℝ} (hG : ∀ i j, G i j = G j i) (i j : Fin 9) :
    T2 G i j = 1 / 4 * (qf G (dir i j j 1 0) ^ 2 + qf G (dir i j j (-1) 0) ^ 2) + (-1 / 2) * (qf G (dir i j j 0 0) ^ 2 + qf G (dir j i i 0 0) ^ 2) := by
  simp only [qf_dir hG]; unfold T2; ring

/-- `ψ` has the average `κ` times the axis moment of order `k`. -/
def Av (g : Boson 2 → ℝ) (f : SmoothCore 2) (k : ℕ) (ψ : Boson 2 → ℝ) (κ : ℝ) : Prop :=
  Integrable (fun X => g X * ψ X * ‖f X‖ ^ 2) ∧ ∫ X, g X * ψ X * ‖f X‖ ^ 2 = κ * J (φ g e8 k) f

theorem Av.add {f : SmoothCore 2} {k : ℕ} {ψ ψ' : Boson 2 → ℝ} {κ κ' : ℝ} (h : Av g f k ψ κ) (h' : Av g f k ψ' κ') : Av g f k (fun X => ψ X + ψ' X) (κ + κ') := by
  have e : (fun X => g X * (ψ X + ψ' X) * ‖f X‖ ^ 2) = fun X => g X * ψ X * ‖f X‖ ^ 2 + g X * ψ' X * ‖f X‖ ^ 2 := funext fun X => by ring
  refine ⟨by rw [e]; exact h.1.add h'.1, ?_⟩
  rw [e, integral_add h.1 h'.1, h.2, h'.2]; ring

theorem Av.smul {f : SmoothCore 2} {k : ℕ} {ψ : Boson 2 → ℝ} {κ : ℝ} (h : Av g f k ψ κ) (r : ℝ) : Av g f k (fun X => r * ψ X) (r * κ) := by
  have e : (fun X => g X * (r * ψ X) * ‖f X‖ ^ 2) = fun X => r * (g X * ψ X * ‖f X‖ ^ 2) := funext fun X => by ring
  refine ⟨by rw [e]; exact h.1.const_mul r, ?_⟩
  rw [e, integral_const_mul, h.2]; ring

theorem Av.sum {f : SmoothCore 2} {k : ℕ} {ι : Type*} (S : Finset ι) {ψ : ι → Boson 2 → ℝ} {κ : ι → ℝ} (h : ∀ i ∈ S, Av g f k (ψ i) (κ i)) : Av g f k (fun X => ∑ i ∈ S, ψ i X) (∑ i ∈ S, κ i) := by
  have e : (fun X => g X * (∑ i ∈ S, ψ i X) * ‖f X‖ ^ 2) = fun X => ∑ i ∈ S, g X * ψ i X * ‖f X‖ ^ 2 := funext fun X => by rw [mul_sum, sum_mul]
  refine ⟨by rw [e]; exact integrable_finsetSum _ fun i hi => (h i hi).1, ?_⟩
  rw [e, integral_finsetSum _ fun i hi => (h i hi).1, sum_mul]; exact sum_congr rfl fun i hi => (h i hi).2

include hc hg
theorem av_dir (k : ℕ) (v : SpinIndex → ℂ) (n : Fin 9 → ℝ) : Av g (comb η v) k (fun X => qf (Γ X) n ^ k) (qf δ n ^ k) := by
  have e : (fun X => g X * qf (Γ X) n ^ k * ‖comb η v X‖ ^ 2) = fun X => φ g n k X * ‖comb η v X‖ ^ 2 := funext fun X => by unfold φ; rw [y_qf]
  refine ⟨?_, ?_⟩
  · rw [e]; exact J_integrable (φ_meas hg n k) (fun X => by rw [abs_of_nonneg (φ_nonneg hg n k X)]; exact φ_le hg n k X) _
  · rw [e, qf_δ]; exact direction hc hg k v n

/-- **The first moment.** -/
theorem first (v : SpinIndex → ℂ) : Av g (comb η v) 1 (fun X => ∑ i, Γ X i i) 9 := by
  have h := Av.sum univ fun i _ => av_dir hc hg 1 v (dir i i i 0 0)
  have e : ∀ G : Fin 9 → Fin 9 → ℝ, (∀ i j, G i j = G j i) → ∀ i, qf G (dir i i i 0 0) ^ 1 = G i i := fun G hG i => by rw [qf_dir hG]; ring
  simp only [e _ (Γ_symm _), e _ δ_symm] at h
  rwa [show ∑ i, δ i i = 9 by unfold δ; simp] at h

/-- **The second moment.** -/
theorem second (v : SpinIndex → ℂ) : Av g (comb η v) 2 (fun X => ∑ i, ∑ j, T2 (Γ X) i j) 99 := by
  have h : Av g (comb η v) 2 (fun X => ∑ i, ∑ j, T2 (Γ X) i j) (∑ i, ∑ j, T2 δ i j) := Av.sum univ fun i _ => Av.sum univ fun j _ => by
    simp only [polar2 (Γ_symm _), polar2 δ_symm]
    have a := av_dir hc hg 2 v
    exact (((a _).add (a _)).smul _).add (((a _).add (a _)).smul _)
  have hd : ∑ i, ∑ j, T2 δ i j = 99 := by
    have z : ∀ i j, T2 δ i j = ((T2i i j : ℤ) : ℝ) := fun i j => by unfold T2 T2i δ; push_cast; split_ifs <;> simp_all
    simp_rw [z]; exact_mod_cast T2i_sum
  rwa [hd] at h

/-- **The third moment.** -/
theorem third (v : SpinIndex → ℂ) : Av g (comb η v) 3 (fun X => ∑ i, ∑ j, ∑ k, T3 (Γ X) i j k) 1287 := by
  have h : Av g (comb η v) 3 (fun X => ∑ i, ∑ j, ∑ k, T3 (Γ X) i j k) (∑ i, ∑ j, ∑ k, T3 δ i j k) := Av.sum univ fun i _ => Av.sum univ fun j _ => Av.sum univ fun k _ => by
    simp only [polar3 (Γ_symm _), polar3 δ_symm]
    have a := av_dir hc hg 3 v
    exact ((((((a _).add (a _)).add (a _)).add (a _)).smul _).add (((a _).add (a _)).smul _) |>.add (((a _).add (a _)).smul _) |>.add (((a _).add (a _)).smul _)).add ((((a _).add (a _)).add (a _)).smul _)
  have hd : ∑ i, ∑ j, ∑ k, T3 δ i j k = 1287 := by
    have z1 : ∀ i, δ i i = 1 := fun i => ite_eq_left rfl
    have z2 : ∀ i j, δ i j ^ 2 = if i = j then 1 else 0 := fun i j => by unfold δ; split_ifs <;> norm_num
    have z3 : ∀ i j k, δ i j * δ j k * δ k i = if i = j ∧ j = k then 1 else 0 := fun i j k => by
      by_cases h1 : i = j
      · subst h1
        by_cases h2 : i = k
        · subst h2; simp [z1]
        · rw [ite_eq_right fun h => h2 h.2]; unfold δ; simp [h2]
      · rw [ite_eq_right fun h => h1 h.1]; unfold δ; simp [h1]
    have z : ∀ i j k, T3 δ i j k = ((T3i i j k : ℤ) : ℝ) := fun i j k => by unfold T3 T3i; rw [z1, z1, z1, z2, z2, z2, z3]; push_cast; ring
    simp_rw [z]; exact_mod_cast T3i_sum
  rwa [hd] at h
omit hc hg

#print axioms compression
#print axioms direction
#print axioms first
#print axioms second
#print axioms third
end
end FCP.AxisAverage
