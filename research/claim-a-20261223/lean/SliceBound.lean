import FrozenSource
import CoreRotation
import OAI.MathematicalPhysics.BFSS.Cutoffs

/-! LOCAL CANDIDATE, not qualified. The frozen inequality on slices of the original smooth core of the SU(2) model.

Colour `c` is frozen: a slice fixes `x_{·c} = r e_o` and lets the other two colours vary over `ℝ^18`. For every core function the
transverse kinetic energy, the oscillator term `r² |z|²` and the original fermion field at the frozen configuration together are at
least `√2 r (⟨J_ab + J_cd⟩ - 2)`, integrated over the slice. The fermion term is the quadratic form of `beta`; `FrozenSource.fermionField_rankOne` identifies it with the
original field. One slice at a time; no rotation type, no cells, no spectrum. -/
set_option autoImplicit false

namespace FCP.SliceBound
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.FrozenInequality FCP.FrozenForm FCP.FrozenSource FCP.CoreRotation

/-- The two unfrozen colours. -/
abbrev Y := EuclideanSpace ℝ (Fin 9 × Fin 2)

/-- `y ↦ r e_o ⊗ e_c + y`. -/
def embLin (c : Fin 3) : Y →ₗ[ℝ] Boson 2 where
  toFun y := WithLp.toLp 2 fun p => ∑ m : Fin 2, if c.succAbove m = p.2 then y (p.1, m) else 0
  map_add' x y := by
    apply PiLp.ext; intro p
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  map_smul' t y := by
    apply PiLp.ext; intro p
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp

theorem embLin_apply (c : Fin 3) (y : Y) (k : Fin 9) (m : Fin 2) : embLin c y (k, c.succAbove m) = y (k, m) := by
  change ∑ m' : Fin 2, (if c.succAbove m' = c.succAbove m then y (k, m') else 0) = _
  simp

theorem embLin_frozen (c : Fin 3) (y : Y) (k : Fin 9) : embLin c y (k, c) = 0 := by
  change ∑ m' : Fin 2, (if c.succAbove m' = c then y (k, m') else 0) = _
  simp [Fin.succAbove_ne]

theorem embLin_norm (c : Fin 3) (y : Y) : ‖embLin c y‖ = ‖y‖ := by
  have h : ‖embLin c y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ∑ a : Fin 3, embLin c y (k, a) ^ 2 = _
    rw [Fin.sum_univ_succAbove _ c, embLin_frozen]
    simp only [embLin_apply]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def embIso (c : Fin 3) : Y →ₗᵢ[ℝ] Boson 2 := ⟨embLin c, embLin_norm c⟩

/-- The frozen configuration. -/
def base (o : Fin 9) (r : ℝ) (c : Fin 3) : Boson 2 := rankOne o r (Pi.single c 1)

def emb (o : Fin 9) (r : ℝ) (c : Fin 3) (y : Y) : Boson 2 := base o r c + embIso c y

theorem emb_isometry (o : Fin 9) (r : ℝ) (c : Fin 3) : Isometry (emb o r c) :=
  (IsometryEquiv.addLeft (base o r c)).isometry.comp (embIso c).isometry

theorem emb_apply (o : Fin 9) (r : ℝ) (c : Fin 3) (y : Y) (k : Fin 9) (m : Fin 2) :
    emb o r c y (k, c.succAbove m) = y (k, m) := by
  change base o r c (k, c.succAbove m) + embLin c y (k, c.succAbove m) = _
  rw [embLin_apply]
  have : base o r c (k, c.succAbove m) = 0 := by
    change (if k = o then r * (Pi.single c (1 : ℝ) : Fin 3 → ℝ) (c.succAbove m) else 0) = 0
    rw [Pi.single_eq_of_ne (Fin.succAbove_ne c m)]; simp
  rw [this, zero_add]

theorem emb_frozen (o : Fin 9) (r : ℝ) (c : Fin 3) (y : Y) (k : Fin 9) : emb o r c y (k, c) = if k = o then r else 0 := by
  change base o r c (k, c) + embLin c y (k, c) = _
  rw [embLin_frozen, add_zero]
  change (if k = o then r * (Pi.single c (1 : ℝ) : Fin 3 → ℝ) c else 0) = _
  rw [Pi.single_eq_same, mul_one]

variable (o : Fin 9) (r : ℝ) (c : Fin 3)

theorem slice_continuous (f : SmoothCore 2) : Continuous fun y => f (emb o r c y) :=
  f.continuous.comp (emb_isometry o r c).continuous

theorem slice_support (f : SmoothCore 2) : HasCompactSupport fun y => f (emb o r c y) :=
  f.hasCompactSupport.comp_isClosedEmbedding (emb_isometry o r c).isClosedEmbedding

theorem slice_memLp (f : SmoothCore 2) : MemLp (fun y => f (emb o r c y)) 2 (volume : Measure Y) :=
  (slice_continuous o r c f).memLp_of_hasCompactSupport (slice_support o r c f)

/-- Restriction to the slice, as an element of `L²(ℝ^18)`. -/
def slice : SmoothCore 2 →ₗ[ℂ] Lp (Fermion 2) 2 (volume : Measure Y) where
  toFun f := (slice_memLp o r c f).toLp _
  map_add' f g := by rw [← MemLp.toLp_add]; rfl
  map_smul' t f := by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl

theorem slice_inner (f g : SmoothCore 2) :
    inner ℂ (slice o r c f) (slice o r c g) = ∫ y, inner ℂ (f (emb o r c y)) (g (emb o r c y)) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(slice_memLp o r c f).coeFn_toLp, (slice_memLp o r c g).coeFn_toLp] with y h1 h2
  change inner ℂ (((slice_memLp o r c f).toLp _ : Y → Fermion 2) y) (((slice_memLp o r c g).toLp _ : Y → Fermion 2) y) = _
  rw [h1, h2]

theorem slice_integrable (f g : SmoothCore 2) :
    Integrable (fun y => inner ℂ (f (emb o r c y)) (g (emb o r c y))) (volume : Measure Y) :=
  ((slice_continuous o r c f).inner (slice_continuous o r c g)).integrable_of_hasCompactSupport
    ((slice_support o r c f).mono fun y hy h0 => hy (by
      change inner ℂ (f (emb o r c y)) _ = 0
      rw [show f (emb o r c y) = 0 from h0, inner_zero_left]))

theorem sym_of_pointwise {T : SmoothCore 2 →ₗ[ℂ] SmoothCore 2}
    (h : ∀ f g x, inner ℂ (T f x) (g x) = inner ℂ (f x) (T g x)) : Sym (slice o r c) T := fun f g => by
  rw [slice_inner, slice_inner]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => h f g _)

theorem sym_coord (k : Fin 9) (a : Fin 3) : Sym (slice o r c) (coord (N := 2) k a) :=
  sym_of_pointwise o r c fun f g x => by
    change inner ℂ ((x (k, a) : ℂ) • f x) (g x) = inner ℂ (f x) ((x (k, a) : ℂ) • g x)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem sym_majorana (M : AlgebraData 2) (β : SpinIndex) (a : Fin 3) : Sym (slice o r c) (majorana M β a) :=
  sym_of_pointwise o r c fun f g x => (M.theta_selfAdjoint β a).isSymmetric (f x) (g x)

theorem slice_hasFDerivAt (f : SmoothCore 2) (y : Y) : HasFDerivAt (fun y => f (emb o r c y))
    ((fderiv ℝ (f : Boson 2 → Fermion 2) (emb o r c y)).comp (embIso c).toContinuousLinearMap) y := by
  have h1 : HasFDerivAt (emb o r c) (embIso c).toContinuousLinearMap y :=
    ((embIso c).toContinuousLinearMap.hasFDerivAt).const_add _
  exact ((f.contDiff.differentiable (by simp)) _).hasFDerivAt.comp y h1

theorem embIso_single (k : Fin 9) (m : Fin 2) :
    embIso c (EuclideanSpace.single (k, m) 1) = EuclideanSpace.single (k, c.succAbove m) 1 := by
  apply PiLp.ext
  rintro ⟨l, a⟩
  refine Fin.succAboveCases c ?_ (fun m' => ?_) a
  · change embLin c _ (l, c) = _
    rw [embLin_frozen]
    simp [(Fin.succAbove_ne c m).symm]
  · change embLin c _ (l, c.succAbove m') = _
    rw [embLin_apply]
    simp [Prod.ext_iff]

theorem slice_derivative (f : SmoothCore 2) (y : Y) (k : Fin 9) (m : Fin 2) :
    fderiv ℝ (fun y => f (emb o r c y)) y (EuclideanSpace.single (k, m) 1) =
      coordinateDerivative k (c.succAbove m) f (emb o r c y) := by
  rw [(slice_hasFDerivAt o r c f y).fderiv, coordinateDerivative_apply]
  change fderiv ℝ _ _ (embIso c _) = _
  rw [embIso_single]

section Parts
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private def innerRealLinear : V →ₗ[ℝ] V →ₗ[ℝ] ℂ where
  toFun f := (innerSL ℂ f).toLinearMap.restrictScalars ℝ
  map_add' f g := by ext x; simp
  map_smul' c f := by
    ext x
    change inner ℂ (c • f) x = c • inner ℂ f x
    exact inner_smul_left_eq_smul f x c

private def innerRealBilin : V →L[ℝ] V →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂ innerRealLinear 1 (by
    intro f g
    change ‖inner ℂ f g‖ ≤ 1 * ‖f‖ * ‖g‖
    simpa using norm_inner_le_norm f g)

/-- Integration by parts in one direction. -/
theorem parts (f g : Y → V) (v : Y) (h1 : Integrable (fun y => inner ℂ (fderiv ℝ f y v) (g y)) volume)
    (h2 : Integrable (fun y => inner ℂ (f y) (fderiv ℝ g y v)) volume) (h3 : Integrable (fun y => inner ℂ (f y) (g y)) volume)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ∫ y, inner ℂ (f y) (fderiv ℝ g y v) = -∫ y, inner ℂ (fderiv ℝ f y v) (g y) :=
  integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := innerRealBilin) h1 h2 h3 (fun x _ => hf x) (fun x _ => hg x)
/-- The same with named derivatives. -/
theorem parts_named {f g f' g' : Y → V} (v : Y) (ef : ∀ y, fderiv ℝ f y v = f' y) (eg : ∀ y, fderiv ℝ g y v = g' y)
    (h1 : Integrable (fun y => inner ℂ (f' y) (g y)) volume) (h2 : Integrable (fun y => inner ℂ (f y) (g' y)) volume)
    (h3 : Integrable (fun y => inner ℂ (f y) (g y)) volume) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ∫ y, inner ℂ (f y) (g' y) = -∫ y, inner ℂ (f' y) (g y) := by
  obtain rfl : (fun y => fderiv ℝ f y v) = f' := funext ef
  obtain rfl : (fun y => fderiv ℝ g y v) = g' := funext eg
  exact parts f g v h1 h2 h3 hf hg
end Parts

theorem slice_parts (k : Fin 9) (m : Fin 2) (f g : SmoothCore 2) :
    inner ℂ (slice o r c f) (slice o r c (coordinateDerivative k (c.succAbove m) g)) =
      -inner ℂ (slice o r c (coordinateDerivative k (c.succAbove m) f)) (slice o r c g) := by
  rw [slice_inner, slice_inner]
  exact parts_named (EuclideanSpace.single (k, m) 1) (fun y => slice_derivative o r c f y k m) (fun y => slice_derivative o r c g y k m)
    (slice_integrable o r c _ g) (slice_integrable o r c f _) (slice_integrable o r c f g)
    (fun y => (slice_hasFDerivAt o r c f y).differentiableAt) (fun y => (slice_hasFDerivAt o r c g y).differentiableAt)

/-- `-i` times a skew operator is symmetric. -/
theorem sym_of_skew {D E : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : D →ₗ[ℂ] E)
    (T : D →ₗ[ℂ] D) (h : ∀ f g, inner ℂ (e f) (e (T g)) = -inner ℂ (e (T f)) (e g)) : Sym e ((-Complex.I) • T) := fun f g => by
  change inner ℂ (e ((-Complex.I) • T f)) (e g) = inner ℂ (e f) (e ((-Complex.I) • T g))
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, h]
  simp

theorem sym_momentum (k : Fin 9) (m : Fin 2) : Sym (slice o r c) (momentum (N := 2) k (c.succAbove m)) :=
  sym_of_skew (slice o r c) (coordinateDerivative k (c.succAbove m)) (slice_parts o r c k m)

theorem slice_coord_frozen (k : Fin 9) (hk : k ≠ o) (f : SmoothCore 2) : slice o r c (coord (N := 2) k c f) = 0 := by
  have h : ∀ y, coord (N := 2) k c f (emb o r c y) = 0 := fun y => by
    change ((emb o r c y (k, c) : ℝ) : ℂ) • f (emb o r c y) = 0
    rw [emb_frozen, ite_eq_right hk, Complex.ofReal_zero, zero_smul]
  have h2 : inner ℂ (slice o r c (coord (N := 2) k c f)) (slice o r c (coord (N := 2) k c f)) = 0 := by
    rw [slice_inner]
    simp only [h, inner_zero_left, integral_zero]
  exact inner_self_eq_zero.mp h2

/-! ### The rotation generator on a slice, abstractly. -/

theorem rotation_pairing {D E : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : D →ₗ[ℂ] E)
    (M : AlgebraData 2) (x p : Fin 9 → Fin 3 → Module.End ℂ D) (t : SpinIndex → Fin 3 → Module.End ℂ D) (ht : ∀ β a, Sym e (t β a))
    (a b : Fin 9) (c : Fin 3) (ha : ∀ g, e (x a c g) = 0) (hb : ∀ g, e (x b c g) = 0) (f : D) :
    inner ℂ (e f) (e (FCP.RotationAlgebra.J M.gamma x p t a b f)) =
      (∑ m : Fin 2, inner ℂ (e f) (e (x a (c.succAbove m) (p b (c.succAbove m) f) - x b (c.succAbove m) (p a (c.succAbove m) f)))) +
        (1 / 4 : ℂ) * quad e (fun s : SpinIndex × Fin 3 => t s.1 s.2) f (spin M a b) := by
  have h1 : FCP.RotationAlgebra.J M.gamma x p t a b f = (∑ k : Fin 3, (x a k (p b k f) - x b k (p a k f))) -
      (Complex.I / 4) • ∑ β, ∑ β', ∑ k, (((M.gamma a * M.gamma b) β β' : ℝ) : ℂ) • t β k (t β' k f) := by
    simp only [FCP.RotationAlgebra.J, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply]
  have h2 : ∀ q s : SpinIndex × Fin 3, spin M a b q s =
      if q.2 = s.2 then -Complex.I * (((M.gamma a * M.gamma b) q.1 s.1 : ℝ) : ℂ) else 0 := fun q s => by
    have e1 : (g M a * g M b) q.1 s.1 = (((M.gamma a * M.gamma b) q.1 s.1 : ℝ) : ℂ) := by
      unfold g
      rw [← Matrix.map_mul (f := Complex.ofRealHom)]
      rfl
    change (-Complex.I * (g M a * g M b) q.1 s.1) * (1 : Matrix (Fin 3) (Fin 3) ℂ) q.2 s.2 = _
    rw [e1, Matrix.one_apply]
    split_ifs <;> simp
  have h3 : quad e (fun s : SpinIndex × Fin 3 => t s.1 s.2) f (spin M a b) = ∑ β, ∑ β', ∑ k,
      -Complex.I * (((M.gamma a * M.gamma b) β β' : ℝ) : ℂ) * inner ℂ (e f) (e (t β k (t β' k f))) := by
    change ∑ q : SpinIndex × Fin 3, ∑ s : SpinIndex × Fin 3, spin M a b q s * inner ℂ (e (t q.1 q.2 f)) (e (t s.1 s.2 f)) = _
    simp only [h2, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun k _ => by rw [ht β k]
  rw [h1, map_sub, inner_sub_right, map_sum, inner_sum, Fin.sum_univ_succAbove _ c, map_sub, ha, hb, sub_zero, inner_zero_right,
    zero_add, sub_eq_add_neg, h3]
  congr 1
  simp only [map_smul, map_sum, inner_smul_right, inner_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem ccr_eval {D : Type*} [AddCommGroup D] [Module ℂ D] {p z : Module.End ℂ D} (h : p * z - z * p = (-Complex.I) • 1) (f : D) :
    p (z f) - z (p f) = (-Complex.I) • f := congrArg (fun T : Module.End ℂ D => T f) h

/-- Evaluation of the canonical relations of the original core. -/
theorem core_ccr (k : Fin 9) (a : Fin 3) (f : SmoothCore 2) :
    momentum (N := 2) k a (coord k a f) - coord k a (momentum k a f) = (-Complex.I) • f := by
  have h := (core_relations FCP.BFSSSU2GaugeG1A.pairedAlgebraData).px k a k a
  rw [ite_eq_left ⟨rfl, rfl⟩] at h
  exact ccr_eval (D := SmoothCore 2) h f

theorem core_pp (k l : Fin 9) (a : Fin 3) (f : SmoothCore 2) :
    momentum (N := 2) k a (momentum l a f) = momentum l a (momentum k a f) :=
  congrArg (fun T : Module.End ℂ (SmoothCore 2) => T f) ((core_relations FCP.BFSSSU2GaugeG1A.pairedAlgebraData).pp k a l a)

theorem core_xx (k l : Fin 9) (a : Fin 3) (f : SmoothCore 2) :
    coord (N := 2) k a (coord l a f) = coord l a (coord k a f) :=
  congrArg (fun T : Module.End ℂ (SmoothCore 2) => T f) ((core_relations FCP.BFSSSU2GaugeG1A.pairedAlgebraData).xx k a l a)

theorem core_car (M : AlgebraData 2) (q s : SpinIndex × Fin 3) (f : SmoothCore 2) :
    majorana M q.1 q.2 (majorana M s.1 s.2 f) + majorana M s.1 s.2 (majorana M q.1 q.2 f) = if q = s then f else 0 := by
  have h := congrArg (fun T : Module.End ℂ (SmoothCore 2) => T f) ((core_relations M).car q.1 q.2 s.1 s.2)
  simp only [← Prod.ext_iff] at h
  split_ifs at h ⊢ <;> exact h

/-- The assembled bound at an abstract carrier. -/
theorem assembled_bound {D E : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : D →ₗ[ℂ] E)
    (M : AlgebraData 2) (x p : Fin 9 → Fin 3 → Module.End ℂ D) (t : SpinIndex → Fin 3 → Module.End ℂ D) (ω : ℝ) (hω : 0 ≤ ω)
    (o : Fin 9) (c : Fin 3) (hx : ∀ k (m : Fin 2), Sym e (x k (c.succAbove m))) (hp : ∀ k (m : Fin 2), Sym e (p k (c.succAbove m)))
    (ht : ∀ β a, Sym e (t β a)) (hfr : ∀ k, k ≠ o → ∀ g, e (x k c g) = 0)
    (cc : ∀ k a f, p k a (x k a f) - x k a (p k a f) = (-Complex.I) • f) (cp : ∀ k l a f, p k a (p l a f) = p l a (p k a f))
    (cx : ∀ k l a f, x k a (x l a f) = x l a (x k a f))
    (car : ∀ (q s : SpinIndex × Fin 3) f, t q.1 q.2 (t s.1 s.2 f) + t s.1 s.2 (t q.1 q.2 f) = if q = s then f else 0)
    {a b a' b' : Fin 9} (h : Axes o a b a' b') (f : D) :
    ω * ((inner ℂ (e f) (e (FCP.RotationAlgebra.J M.gamma x p t a b f))).re +
        (inner ℂ (e f) (e (FCP.RotationAlgebra.J M.gamma x p t a' b' f))).re - 2 * ‖e f‖ ^ 2) ≤
      1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase o, (‖e (p k (c.succAbove m) f)‖ ^ 2 + ω ^ 2 * ‖e (x k (c.succAbove m) f)‖ ^ 2)) +
      1 / 2 * ω * (quad e (fun s : SpinIndex × Fin 3 => t s.1 s.2) f (beta M o (Pi.single c 1))).re := by
  have hn : ∑ k, (Pi.single c (1 : ℝ) : Fin 3 → ℝ) k ^ 2 = 1 := by simp [Pi.single_apply]
  have hq := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  have main := frozen_form_bound (e := e) (p := fun m k => p k (c.succAbove m)) (z := fun m k => x k (c.succAbove m))
    (fun m k => hp k m) (fun m k => hx k m) ω hω f (fun m k => cc k _ f) (fun m k l => cp k l _ f) (fun m k l => cx k l _ f)
    (θ := fun s : SpinIndex × Fin 3 => t s.1 s.2) (fun s => ht s.1 s.2) (fun q s => car q s f) (oneBody M hn h) (oneBody_trace M hn h) h
  have j1 := congrArg Complex.re (rotation_pairing e M x p t ht a b c (hfr a (Ne.symm hq.1.1)) (hfr b (Ne.symm hq.1.2.1)) f)
  have j2 := congrArg Complex.re (rotation_pairing e M x p t ht a' b' c (hfr a' (Ne.symm hq.1.2.2.1)) (hfr b' (Ne.symm hq.1.2.2.2)) f)
  have q4 : ∀ w : ℂ, ((1 / 4 : ℂ) * w).re = 1 / 4 * w.re := fun w => by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have q2 : ∀ w : ℂ, ((1 / 2 : ℂ) * w).re = 1 / 2 * w.re := fun w => by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  rw [Complex.add_re, Complex.re_sum, q4] at j1 j2
  rw [map_smul, map_add, smul_eq_mul, q2, Complex.add_re] at main
  simp only [map_add, inner_add_right, Complex.add_re, Finset.sum_add_distrib] at main
  rw [j1, j2]
  refine le_trans (le_of_eq ?_) (main.trans (le_of_eq ?_))
  · ring
  · simp only [Finset.sum_add_distrib]

/-- Positions of the unfrozen colours. -/
theorem sym_coord_unfrozen (k : Fin 9) (m : Fin 2) : Sym (slice o r c) (coord (N := 2) k (c.succAbove m)) := sym_coord o r c k _

-- Opaque for the final instantiation.
attribute [local irreducible] coord momentum majorana slice quad beta in
set_option maxHeartbeats 1600000 in
/-- **The frozen bound on a slice.** For the original core operators, five distinct axes and any frozen basis colour `c`. -/
theorem slice_frozen_bound (M : AlgebraData 2) (hr : 0 ≤ r) {a b a' b' : Fin 9} (h : Axes o a b a' b') (f : SmoothCore 2) :
    Real.sqrt 2 * r * ((inner ℂ (slice o r c f) (slice o r c (rotation M a b f))).re +
        (inner ℂ (slice o r c f) (slice o r c (rotation M a' b' f))).re - 2 * ‖slice o r c f‖ ^ 2) ≤
      1 / 2 * (∑ m : Fin 2, ∑ k ∈ Finset.univ.erase o, (‖slice o r c (momentum k (c.succAbove m) f)‖ ^ 2 +
        (Real.sqrt 2 * r) ^ 2 * ‖slice o r c (coord k (c.succAbove m) f)‖ ^ 2)) +
      1 / 2 * (Real.sqrt 2 * r) *
        (quad (slice o r c) (fun s : SpinIndex × Fin 3 => majorana M s.1 s.2) f (beta M o (Pi.single c 1))).re := by
  have hω : 0 ≤ Real.sqrt 2 * r := mul_nonneg (Real.sqrt_nonneg _) hr
  have k := assembled_bound (D := SmoothCore 2) (slice o r c) M (coord (N := 2)) (momentum (N := 2)) (majorana M) _ hω o c
    (sym_coord_unfrozen o r c) (sym_momentum o r c) (sym_majorana o r c M) (slice_coord_frozen o r c) core_ccr core_pp core_xx (core_car M) h f
  have r1 : ∀ i j, rotation M i j = FCP.RotationAlgebra.J (A := Module.End ℂ (SmoothCore 2)) M.gamma (coord (N := 2)) (momentum (N := 2)) (majorana M) i j := fun _ _ => rfl
  rw [r1, r1]
  exact k


#print axioms sym_momentum
#print axioms rotation_pairing
#print axioms assembled_bound
#print axioms slice_frozen_bound
end
end FCP.SliceBound
