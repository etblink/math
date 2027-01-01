import OAI.MathematicalPhysics.BFSS.Core

/-! Scalar pullback on the actual BFSS compactly supported smooth core,
including the Haar Jacobian and derivative/position/fermion transport. -/
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNDilation
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open MeasureTheory
variable {N : ℕ}

def pull (s : ℝ) (hs : s ≠ 0) : SmoothCore N →ₗ[ℂ] SmoothCore N where
  toFun f := {
    toFun := fun x => f (s • x)
    contDiff' := f.contDiff.comp (show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Boson N => s • x) by fun_prop)
    hasCompactSupport' := f.hasCompactSupport.comp_smul hs
    tsupport_subset' := by intro x hx; trivial }
  map_add' f g := by
    apply DFunLike.ext
    intro x
    rfl
  map_smul' c f := by
    apply DFunLike.ext
    intro x
    rfl

@[simp] theorem pull_apply (s : ℝ) (hs : s ≠ 0) (f : SmoothCore N) (x : Boson N) :
    pull s hs f x = f (s • x) := rfl

def normFactor (N : ℕ) (s : ℝ) : ℝ := Real.sqrt (s ^ Module.finrank ℝ (Boson N))

def dilate (s : ℝ) (hs : 0 < s) : SmoothCore N →ₗ[ℂ] SmoothCore N :=
  ((normFactor N s : ℝ) : ℂ) • pull s hs.ne'

theorem normFactor_sq (s : ℝ) (hs : 0 < s) :
    normFactor N s ^ 2 = s ^ Module.finrank ℝ (Boson N) :=
  Real.sq_sqrt (pow_nonneg hs.le _)

theorem pull_derivative (s : ℝ) (hs : s ≠ 0) (i : SpaceIndex) (c : ColorIndex N) (f : SmoothCore N) :
    coordinateDerivative i c (pull s hs f) = (s : ℂ) • pull s hs (coordinateDerivative i c f) := by
  apply DFunLike.ext
  intro x
  rw [coordinateDerivative_apply]
  change fderiv ℝ (fun y : Boson N => f (s • y)) x (EuclideanSpace.single (i,c) 1) =
    (s : ℂ) • coordinateDerivative i c f (s • x)
  rw [coordinateDerivative_apply]
  have hf := (f.contDiff.differentiable (by simp)).differentiableAt (x := s • x)
  have hd := hf.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s)
  change fderiv ℝ ((f : Boson N → Fermion N) ∘ fun y : Boson N => s • y) x _ = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

theorem pull_position (s : ℝ) (hs : s ≠ 0) (i : SpaceIndex) (c : ColorIndex N) (f : SmoothCore N) :
    position i c (pull s hs f) = ((s⁻¹ : ℝ) : ℂ) • pull s hs (position i c f) := by
  apply DFunLike.ext
  intro x
  change ((coordinate i c x : ℝ) : ℂ) • f (s • x) =
    ((s⁻¹ : ℝ) : ℂ) • (((coordinate i c (s • x) : ℝ) : ℂ) • f (s • x))
  rw [smul_smul]
  congr 1
  change (x (i,c) : ℂ) = (s⁻¹ : ℝ) * (↑(s * x (i,c)) : ℂ)
  push_cast
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  field_simp [hsc]

theorem pull_fermion (M : AlgebraData N) (s : ℝ) (hs : s ≠ 0)
    (a : SpinIndex) (c : ColorIndex N) (f : SmoothCore N) :
    M.fermionAction a c (pull s hs f) = pull s hs (M.fermionAction a c f) := by
  apply DFunLike.ext
  intro x
  rfl

theorem dilate_derivative (s : ℝ) (hs : 0 < s) (i : SpaceIndex) (c : ColorIndex N) (f : SmoothCore N) :
    coordinateDerivative i c (dilate s hs f) = (s : ℂ) • dilate s hs (coordinateDerivative i c f) := by
  simp only [dilate, LinearMap.smul_apply, map_smul, pull_derivative, smul_smul]
  rw [mul_comm ((normFactor N s : ℝ) : ℂ) (s : ℂ)]

theorem dilate_position (s : ℝ) (hs : 0 < s) (i : SpaceIndex) (c : ColorIndex N) (f : SmoothCore N) :
    position i c (dilate s hs f) = ((s⁻¹ : ℝ) : ℂ) • dilate s hs (position i c f) := by
  simp only [dilate, LinearMap.smul_apply, map_smul, pull_position, smul_smul]
  rw [mul_comm ((normFactor N s : ℝ) : ℂ) ((s⁻¹ : ℝ) : ℂ)]

theorem dilate_fermion (M : AlgebraData N) (s : ℝ) (hs : 0 < s)
    (a : SpinIndex) (c : ColorIndex N) (f : SmoothCore N) :
    M.fermionAction a c (dilate s hs f) = dilate s hs (M.fermionAction a c f) := by
  simp only [dilate, LinearMap.smul_apply, map_smul, pull_fermion]

theorem pull_inner (s : ℝ) (hs : 0 < s) (f g : SmoothCore N) :
    inner ℂ (coreToL2 (pull s hs.ne' f)) (coreToL2 (pull s hs.ne' g)) =
      (s ^ Module.finrank ℝ (Boson N))⁻¹ • inner ℂ (coreToL2 f) (coreToL2 g) := by
  rw [coreToL2_inner, coreToL2_inner]
  simp only [pull_apply]
  exact Measure.integral_comp_smul_of_nonneg volume (fun x => inner ℂ (f x) (g x)) s (hR := hs.le)

theorem dilate_inner (s : ℝ) (hs : 0 < s) (f g : SmoothCore N) :
    inner ℂ (coreToL2 (dilate s hs f)) (coreToL2 (dilate s hs g)) =
      inner ℂ (coreToL2 f) (coreToL2 g) := by
  simp only [dilate, LinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    pull_inner s hs]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change (↑(normFactor N s) : ℂ) * (↑(normFactor N s) * (↑((s ^ Module.finrank ℝ (Boson N))⁻¹) *
    inner ℂ (coreToL2 f) (coreToL2 g))) = _
  have hsq := normFactor_sq (N := N) s hs
  have hne : s ^ Module.finrank ℝ (Boson N) ≠ 0 := pow_ne_zero _ hs.ne'
  have hfac : normFactor N s * normFactor N s * (s ^ Module.finrank ℝ (Boson N))⁻¹ = 1 := by
    rw [← pow_two, hsq, mul_inv_cancel₀ hne]
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hfac, Complex.ofReal_one, one_mul]

theorem dilate_norm (s : ℝ) (hs : 0 < s) (f : SmoothCore N) :
    ‖coreToL2 (dilate s hs f)‖ = ‖coreToL2 f‖ := by
  have h := congrArg Complex.re (dilate_inner s hs f f)
  have hsq : ‖coreToL2 (dilate s hs f)‖ ^ 2 = ‖coreToL2 f‖ ^ 2 :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans (h.trans (inner_self_eq_norm_sq (𝕜 := ℂ) _))
  nlinarith only [hsq, norm_nonneg (coreToL2 (dilate s hs f)), norm_nonneg (coreToL2 f)]

theorem dilate_apply (s : ℝ) (hs : 0 < s) (f : SmoothCore N) (x : Boson N) :
    dilate s hs f x = ((normFactor N s : ℝ) : ℂ) • f (s • x) := rfl

theorem normFactor_pos (s : ℝ) (hs : 0 < s) : 0 < normFactor N s :=
  Real.sqrt_pos.2 (pow_pos hs _)

theorem dilate_surjective (s : ℝ) (hs : 0 < s) :
    Function.Surjective (dilate (N := N) s hs) := by
  intro f
  let t := ((normFactor N s : ℝ) : ℂ)
  have ht : t ≠ 0 := by
    dsimp [t]
    exact_mod_cast (normFactor_pos (N := N) s hs).ne'
  refine ⟨t⁻¹ • pull s⁻¹ (inv_ne_zero hs.ne') f, ?_⟩
  apply DFunLike.ext
  intro x
  rw [dilate_apply]
  change t • (t⁻¹ • f (s⁻¹ • (s • x))) = f x
  rw [smul_smul, mul_inv_cancel₀ ht, one_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- Spatial linear transformations commute with scalar pullback. The
fiber action is a constant complex-linear map, so pointwise equivariance
is preserved. Instantiation at GaugeData remains separate. -/
theorem dilate_equivariant (s : ℝ) (hs : 0 < s) (f : SmoothCore N)
    (T : Boson N →ₗ[ℝ] Boson N) (A : Fermion N →ₗ[ℂ] Fermion N)
    (h : ∀ x, f (T x) = A (f x)) (x : Boson N) :
    dilate s hs f (T x) = A (dilate s hs f x) := by
  rw [dilate_apply, dilate_apply, ← T.map_smul s x, h (s • x), A.map_smul]

end
end FCP.BMNDilation
#print axioms FCP.BMNDilation.pull
#print axioms FCP.BMNDilation.pull_apply
#print axioms FCP.BMNDilation.normFactor_sq
#print axioms FCP.BMNDilation.pull_derivative
#print axioms FCP.BMNDilation.pull_position
#print axioms FCP.BMNDilation.pull_fermion
#print axioms FCP.BMNDilation.dilate_derivative
#print axioms FCP.BMNDilation.dilate_position
#print axioms FCP.BMNDilation.dilate_fermion
#print axioms FCP.BMNDilation.pull_inner
#print axioms FCP.BMNDilation.dilate_inner
#print axioms FCP.BMNDilation.dilate_norm
#print axioms FCP.BMNDilation.dilate_apply
#print axioms FCP.BMNDilation.normFactor_pos
#print axioms FCP.BMNDilation.dilate_surjective
#print axioms FCP.BMNDilation.dilate_equivariant
