import BFSSFixed52SphereLaw
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace FCP.BFSSFixed52GaussianVolume
open MeasureTheory Matrix Real
open scoped MatrixOrder Kronecker
abbrev Color := Fin 3
abbrev Index := Fin 9 × Color
abbrev Boson := EuclideanSpace ℝ Index
abbrev Mat := Matrix Color Color ℝ

def block (A : Mat) : Matrix Index Index ℝ :=
  (1 : Matrix (Fin 9) (Fin 9) ℝ) ⊗ₖ A

def quad (A : Mat) (x : Index → ℝ) := x ⬝ᵥ (block A *ᵥ x)

theorem block_factor {A : Mat} (ha : A.PosDef) :
    ∃ B : Matrix Index Index ℝ, Bᵀ * B = block A ∧ |B.det| = (√A.det) ^ 9 := by
  have h := ha.posSemidef.nonneg
  let S := CFC.sqrt A
  have hs : Sᵀ = S := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (show Sᴴ = S from (CFC.sqrt_nonneg A).posSemidef.isHermitian)
  have hm : S * S = A := CFC.sqrt_mul_sqrt_self A h
  have ht : (block S)ᵀ = block S := by
    change ((1 : Matrix (Fin 9) (Fin 9) ℝ)ᵀ ⊗ₖ Sᵀ) = block S
    rw [hs, transpose_one]
    rfl
  refine ⟨block S, ?_, ?_⟩
  · rw [ht, block, ← mul_kronecker_mul, one_mul, hm]; rfl
  · have hd : |S.det| = √A.det := by
      rw [← Real.sqrt_sq_eq_abs, sq, ← det_mul, hm]
    rw [block, det_kronecker, det_one, one_pow, one_mul, abs_pow, hd, Fintype.card_fin]

private theorem boson_pi (f : (Index → ℝ) → ℝ) :
    (∫ x : Boson, f x.ofLp) = ∫ x, f x := by
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp Index).integral_comp
    (MeasurableEquiv.toLp 2 (Index → ℝ)).symm.measurableEmbedding f

theorem insertion_transport {A : Mat} (ha : A.PosDef) :
    ∃ B : Matrix Index Index ℝ, Bᵀ * B = block A ∧ B.det ≠ 0 ∧
    ∀ P : (Index → ℝ) → ℝ, Measurable P →
    (∫ x : Boson, P x.ofLp * exp (-quad A x.ofLp)) =
      (∫ y : Index → ℝ, P (B⁻¹ *ᵥ y) * exp (-(y ⬝ᵥ y))) / (√A.det) ^ 9 := by
  obtain ⟨B, hB, hd⟩ := block_factor ha
  have hn : B.det ≠ 0 := abs_pos.mp (hd.symm ▸ pow_pos (Real.sqrt_pos.mpr ha.det_pos) 9)
  refine ⟨B, hB, hn, ?_⟩
  intro P hP
  let g := fun y : Index → ℝ => P (B⁻¹ *ᵥ y) * exp (-(y ⬝ᵥ y))
  have hg : Measurable g := by
    change Measurable (fun y => P (toLin' B⁻¹ y) * exp (-(y ⬝ᵥ y)))
    unfold dotProduct
    fun_prop
  have he (x : Index → ℝ) : P x * exp (-quad A x) = g (toLin' B x) := by
    rw [toLin'_apply, quad, ← hB, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    unfold g
    rw [mulVec_mulVec, nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hn), one_mulVec]
  rw [boson_pi (fun x => P x * exp (-quad A x))]
  simp_rw [he]
  rw [← integral_map (toLin' B).continuous_of_finiteDimensional.measurable.aemeasurable
    hg.aestronglyMeasurable, Real.map_matrix_volume_pi_eq_smul_volume_pi hn,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, hd, smul_eq_mul,
    div_eq_inv_mul]

theorem gaussian_volume {A : Mat} (ha : A.PosDef) :
    (∫ x : Boson, exp (-quad A x.ofLp)) = (√π) ^ 27 / (√A.det) ^ 9 := by
  obtain ⟨_, _, _, h⟩ := insertion_transport ha
  have ht := h (fun _ => 1) measurable_const
  simp only [one_mul] at ht
  rw [ht]
  have he (y : Index → ℝ) : exp (-(y ⬝ᵥ y)) = ∏ i, exp (-1 * y i ^ 2) := by
    rw [← Real.exp_sum]
    simp [dotProduct, sq]
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => exp (-1 * t ^ 2)),
    integral_gaussian 1, div_one]
  simp [Index, Color]

open FCP.BFSSFixed52SphereLaw

def precision (γ h k : ℝ) (n m : Axis) : Mat :=
  γ • (1 : Mat) - (h • vecMulVec n.val.ofLp n.val.ofLp + k • vecMulVec m.val.ofLp m.val.ofLp)

private theorem unit_sq (n : Axis) : ∑ i, n.val i ^ 2 = 1 := by
  have ht := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) n.val
  rw [mem_sphere_zero_iff_norm.mp n.property] at ht
  simpa [Real.norm_eq_abs] using ht.symm

private theorem eval_precision (γ h k : ℝ) (n m : Axis) (x : Color → ℝ) :
    x ⬝ᵥ (precision γ h k n m *ᵥ x) =
    γ * (∑ i, x i ^ 2) - h * (∑ i, n.val i * x i) ^ 2 - k * (∑ i, m.val i * x i) ^ 2 := by
  simp only [precision, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, op_smul_eq_mul]
  rw [dotProduct_comm x n.val.ofLp, dotProduct_comm x m.val.ofLp]
  simp only [dotProduct, sq]
  ring

theorem precision_pos {γ h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hg : h + k < γ)
    (n m : Axis) : (precision γ h k n m).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · change (precision γ h k n m)ᴴ = _
    ext i j
    simp [precision, Matrix.one_apply, vecMulVec_apply, mul_comm, eq_comm]
  intro x hx
  rw [star_trivial, eval_precision]
  have bound (a : Axis) : (∑ i, a.val i * x i) ^ 2 ≤ ∑ i, x i ^ 2 := by
    simpa only [unit_sq a, one_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a.val.ofLp x
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hp : 0 < ∑ j, x j ^ 2 := Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  linarith [mul_le_mul_of_nonneg_left (bound n) hh, mul_le_mul_of_nonneg_left (bound m) hk,
    mul_lt_mul_of_pos_right hg hp]

private theorem columns (A : Mat) (x : Index → ℝ) :
    quad A x = ∑ i : Fin 9, (fun j => x (i,j)) ⬝ᵥ (A *ᵥ (fun j => x (i,j))) := by
  have he (i : Fin 9) (j : Color) : (block A *ᵥ x) (i,j) =
      (A *ᵥ (fun l => x (i,l))) j := by
    simp [mulVec, dotProduct, block, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      ite_mul]
  rw [quad, dotProduct, Fintype.sum_prod_type]
  simp only [he, dotProduct]

def profile (a b : ℝ) (n : Axis) (x : Boson) :=
  a * (∑ i : Fin 9, ∑ j : Color, x (i,j) ^ 2) -
    (a - b) * ∑ i : Fin 9, (∑ j : Color, n.val j * x (i,j)) ^ 2

theorem profile_pair (a b c : ℝ) (n m : Axis) (x : Boson) :
    (profile a b n x + profile c b m x) / 2 =
      quad (precision ((a+c)/2) ((a-b)/2) ((c-b)/2) n m) x.ofLp := by
  rw [columns]
  simp only [eval_precision, Finset.sum_sub_distrib, ← Finset.mul_sum, profile]
  ring

open FCP.BFSSFixed52ScalarMargin FCP.BFSSFixed52OrientationMoment

theorem precision_det {γ : ℝ} (hg : 0 < γ) (h k : ℝ) (n m : Axis) :
    (precision γ h k n m).det = γ * ((γ-h)*(γ-k) - h*k*(dot n m)^2) := by
  have hu (a : Axis) : ∑ i, a.val i * a.val i = 1 := by simpa only [sq] using unit_sq a
  rw [precision, paired_gaussian_determinant γ h k hg.ne' _ _ (hu n) (hu m)]
  simp [dot, PiLp.inner_apply, mul_comm]

theorem profile_volume {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) (n m : Axis) :
    let γ := (a+c)/2
    let h := (a-b)/2
    let k := (c-b)/2
    let D := (γ-h)*(γ-k) - h*k*(dot n m)^2
    (∫ x : Boson, exp (-((profile a b n x + profile c b m x)/2))) =
      (π ^ 13 * √π / (γ ^ 4 * √γ)) * (1 / (D ^ 4 * √D)) := by
  intro γ h k D
  have hg : 0 < γ := by unfold γ; linarith
  have hp : (precision γ h k n m).PosDef := precision_pos (by unfold h; linarith)
    (by unfold k; linarith) (by unfold h k γ; linarith) n m
  simp_rw [profile_pair]
  rw [gaussian_volume hp, precision_det hg, Real.sqrt_mul hg.le, mul_pow]
  have pow9 (t : ℝ) (ht : 0 < t) : (√t) ^ 9 = t ^ 4 * √t := by
    rw [show 9 = 2 * 4 + 1 by decide, pow_succ, pow_mul, Real.sq_sqrt ht.le]
  have hd : 0 < D := pos_of_mul_pos_right ((precision_det hg h k n m) ▸ hp.det_pos) hg.le
  have hπ : (√π) ^ 27 = π ^ 13 * √π := by
    rw [show 27 = 2 * 13 + 1 by decide, pow_succ, pow_mul, Real.sq_sqrt pi_pos.le]
  rw [pow9 γ hg, pow9 D hd, hπ, div_mul_eq_div_div, div_eq_mul_one_div _ (D ^ 4 * √D)]

abbrev Pair := Axis × Axis
def kernel (a b c : ℝ) (z : Pair) (x : Boson) :=
  exp (-((profile a b z.1 x + profile c b z.2 x)/2))

def averaged (a b : ℝ) (x : Boson) :=
  ∫ n, exp (-profile a b n x / 2) ∂law

private theorem kernel_integral {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) (z : Pair) :
    (∫ x, kernel a b c z x) =
      (√π) ^ 27 / (√(precision ((a+c)/2) ((a-b)/2) ((c-b)/2) z.1 z.2).det) ^ 9 := by
  unfold kernel
  simp_rw [profile_pair]
  exact gaussian_volume (precision_pos (by linarith) (by linarith) (by linarith) z.1 z.2)

set_option maxHeartbeats 1200000 in
theorem kernel_integrable {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) :
    Integrable (Function.uncurry (kernel a b c)) ((law.prod law).prod volume) := by
  let γ := (a+c)/2
  let h := (a-b)/2
  let k := (c-b)/2
  have hg : 0 < γ := by unfold γ; linarith
  have hp (z : Pair) : 0 < (precision γ h k z.1 z.2).det :=
    (precision_pos (by unfold h; linarith) (by unfold k; linarith)
      (by unfold h k γ; linarith) z.1 z.2).det_pos
  have hm : Continuous (Function.uncurry (kernel a b c)) := by
    unfold Function.uncurry kernel profile
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro z
    change Integrable (kernel a b c z) volume
    by_contra hn
    have hz := kernel_integral hb ha hc z
    rw [integral_undef hn] at hz
    exact (div_pos (pow_pos (Real.sqrt_pos.mpr pi_pos) 27)
      (pow_pos (Real.sqrt_pos.mpr (hp z)) 9)).ne hz
  · have hn (z : Pair) (x : Boson) :
        ‖Function.uncurry (kernel a b c) (z,x)‖ = kernel a b c z x :=
      Real.norm_of_nonneg (exp_pos _).le
    simp_rw [hn, kernel_integral hb ha hc]
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply Continuous.div continuous_const
    · change Continuous (fun z : Pair => (√(precision γ h k z.1 z.2).det) ^ 9)
      simp_rw [precision_det hg]
      unfold dot
      fun_prop
    · intro z
      exact pow_ne_zero _ (Real.sqrt_pos.mpr (hp z)).ne'

theorem averaged_swap {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) :
    (∫ x, averaged a b x * averaged c b x) =
      ∫ z, (∫ x, kernel a b c z x) ∂law.prod law := by
  rw [integral_integral_swap (kernel_integrable hb ha hc)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only [averaged]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only [kernel]
  rw [← Real.exp_add]
  congr 1
  ring

theorem averaged_rational {a b c : ℚ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) :
    (∫ x, averaged a b x * averaged c b x) =
      gaussianCommonScale b * (rationalOrientation a b c 0 0 0 : ℝ) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have ha' : (b : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (b : ℝ) ≤ c := by exact_mod_cast hc
  rw [averaged_swap hb' ha' hc']
  unfold kernel
  simp_rw [profile_volume hb' ha' hc']
  rw [integral_const_mul]
  simpa only [Nat.mul_zero, Nat.add_zero, pow_zero, div_one] using
    sphere_rational_replay hb ha hc 0 0 0 (by decide)

#print axioms block_factor
#print axioms insertion_transport
#print axioms gaussian_volume
#print axioms precision_pos
#print axioms profile_pair
#print axioms precision_det
#print axioms profile_volume
#print axioms kernel_integrable
#print axioms averaged_swap
#print axioms averaged_rational
end FCP.BFSSFixed52GaussianVolume
