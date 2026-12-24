import HeavySector
import KernelSmoothing

/-! LOCAL CANDIDATE, not qualified. Core functions of finite rotation type, and approximation by them.

`fin` is the space of core functions lying in a finite-dimensional rotation-stable space. It contains `χ(|x|) p(x) ω` for every polynomial `p`. For a core function `φ`,
the smoothing of `φ` with the kernel `(1 - |x-y|²/R²)ⁿ`, times a radial cut-off, is such a function. It is gauge invariant if `φ` is, because the kernel is invariant
under orthogonal maps. These functions converge to `φ` in `L²` and in the charge form. No group averaging and no Peter-Weyl theorem is used. -/
set_option autoImplicit false

namespace FCP.FiniteCore
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.SliceTypeBound FCP.TypeStates FCP.HeavyRaise FCP.WeakRotation FCP.KernelSmoothing

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

/-- Core functions of finite rotation type. -/
def fin : Submodule ℂ (SmoothCore 2) where
  carrier := {f | ∃ W : Submodule ℂ (SmoothCore 2), FiniteDimensional ℂ W ∧ Stable (rot M) (fun _ => True) W ∧ f ∈ W}
  zero_mem' := ⟨⊥, inferInstance, fun c d _ _ w hw => by rw [(Submodule.mem_bot ℂ).mp hw, map_zero]; exact Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨W₁, f1, s1, h1⟩ ⟨W₂, f2, s2, h2⟩
    refine ⟨W₁ ⊔ W₂, inferInstance, fun c d _ _ w hw => ?_, Submodule.add_mem_sup h1 h2⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add]; exact Submodule.add_mem_sup (s1 c d trivial trivial x hx) (s2 c d trivial trivial y hy)
  smul_mem' := fun r _ ⟨W, h1, h2, h3⟩ => ⟨W, h1, h2, W.smul_mem r h3⟩

/-- `χ_h ω`, with `χ_h` the radial cut-off equal to one for `h |x|² ≤ 1`. -/
def bump (h : ℝ) (hh : 0 < h) : Fermion 2 →ₗ[ℂ] SmoothCore 2 where
  toFun ω := {
    toFun := fun x => (radialCutoff 2 h x : ℂ) • ω
    contDiff' := (Complex.ofRealCLM.contDiff.comp (radialCutoff_smooth h)).smul contDiff_const
    hasCompactSupport' := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Boson 2) (Real.sqrt (2 / h))) fun x hx => ?_
      have h1 : radialCutoff 2 h x = 0 := by
        by_contra h0
        exact hx (mem_closedBall_zero_iff.mpr (radialCutoff_radius hh x h0))
      change (radialCutoff 2 h x : ℂ) • ω = 0
      rw [h1, Complex.ofReal_zero, zero_smul]
    tsupport_subset' := by intro x hx; trivial }
  map_add' ω η := by
    apply DFunLike.ext; intro x
    exact smul_add (radialCutoff 2 h x : ℂ) ω η
  map_smul' c ω := by
    apply DFunLike.ext; intro x
    exact smul_comm (radialCutoff 2 h x : ℂ) c ω

variable {h : ℝ} (hh : 0 < h)

theorem bump_apply (ω : Fermion 2) (x : Boson 2) : bump h hh ω x = (radialCutoff 2 h x : ℂ) • ω := rfl

theorem bump_derivative (ω : Fermion 2) (k : Fin 9) (a : ColorIndex 2) (x : Boson 2) :
    coordinateDerivative k a (bump h hh ω) x = (cutoffGradient (radialCutoff 2 h) x (k, a) : ℂ) • ω := by
  have h1 : HasFDerivAt (fun y => (radialCutoff 2 h y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (radialCutoff 2 h) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((radialCutoff_smooth h).differentiable (by simp) x).hasFDerivAt
  have h2 := (h1.smul_const ω).fderiv
  change fderiv ℝ (fun y => (radialCutoff 2 h y : ℂ) • ω) x (EuclideanSpace.single (k, a) 1) = _
  rw [h2]; rfl

theorem rotation_bump {i j : Fin 9} (hij : i ≠ j) (ω : Fermion 2) :
    rot M i j (bump h hh ω) = bump h hh ((-(Complex.I / 4)) • FCP.CoreEstimate.fiberQuadratic M i j ω) := by
  rw [rot_eq _ hij]
  apply DFunLike.ext
  intro x
  obtain ⟨c, hc⟩ := radialCutoff_radial (N := 2) h
  rw [FCP.CoreEstimate.rotation_apply, bump_apply, bump_apply]
  have h1 : ∀ a, (x (i, a) : ℂ) • coordinateDerivative j a (bump h hh ω) x - (x (j, a) : ℂ) • coordinateDerivative i a (bump h hh ω) x = 0 := fun a => by
    have e : ∀ k, cutoffGradient (radialCutoff 2 h) x (k, a) = c x * x (k, a) := fun k => by rw [hc]; rfl
    rw [bump_derivative, bump_derivative, e, e, smul_smul, smul_smul, ← sub_smul]
    rw [show (x (i, a) : ℂ) * ((c x * x (j, a) : ℝ) : ℂ) - (x (j, a) : ℂ) * ((c x * x (i, a) : ℝ) : ℂ) = 0 by push_cast; ring, zero_smul]
  rw [Finset.sum_eq_zero fun a _ => h1 a, smul_zero, zero_sub, map_smul, smul_smul, smul_smul, ← neg_smul]
  congr 1; ring

theorem range_stable : Stable (rot M) (fun _ => True) (LinearMap.range (bump h hh)) := by
  rintro i j - - _ ⟨ω, rfl⟩
  by_cases hij : i = j
  · have h1 := (FCP.FrameField.rot_rotations M).anti i i
    have h2 : (2 : ℂ) • rot M i i = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
    rw [← hij, (smul_eq_zero.mp h2).resolve_left two_ne_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  · rw [rotation_bump hh hij]; exact ⟨_, rfl⟩

include hh in
theorem exists_bump (ω : Fermion 2) : ∃ f ∈ fin, ∀ x, f x = (radialCutoff 2 h x : ℂ) • ω :=
  ⟨bump h hh ω, ⟨LinearMap.range (bump h hh), inferInstance, range_stable hh, LinearMap.mem_range_self _ _⟩, bump_apply hh ω⟩

section Polynomials

/-- Multiplication by `a` keeps the finite type. -/
def Poly (a : Boson 2 → ℝ) : Prop := ∀ g ∈ fin, ∃ g' ∈ fin, ∀ x, g' x = (a x : ℂ) • g x

theorem poly_const (c : ℝ) : Poly fun _ => c := fun g hg => ⟨(c : ℂ) • g, fin.smul_mem _ hg, fun _ => rfl⟩

theorem poly_add {a b : Boson 2 → ℝ} (ha : Poly a) (hb : Poly b) : Poly fun x => a x + b x := fun g hg => by
  obtain ⟨g₁, h1, e1⟩ := ha g hg
  obtain ⟨g₂, h2, e2⟩ := hb g hg
  refine ⟨g₁ + g₂, fin.add_mem h1 h2, fun x => ?_⟩
  change g₁ x + g₂ x = _
  rw [e1, e2, Complex.ofReal_add, add_smul]

theorem poly_mul {a b : Boson 2 → ℝ} (ha : Poly a) (hb : Poly b) : Poly fun x => a x * b x := fun g hg => by
  obtain ⟨g₁, h1, e1⟩ := hb g hg
  obtain ⟨g₂, h2, e2⟩ := ha g₁ h1
  exact ⟨g₂, h2, fun x => by rw [e2, e1, smul_smul, Complex.ofReal_mul]⟩

theorem poly_sum {ι : Type*} (s : Finset ι) {a : ι → Boson 2 → ℝ} (ha : ∀ i ∈ s, Poly (a i)) : Poly fun x => ∑ i ∈ s, a i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact poly_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact poly_add (ha i (Finset.mem_insert_self _ _)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem poly_coord (p : Fin 9 × Fin 3) : Poly fun x => x p := fun g ⟨F, f1, f2, f3⟩ => by
  obtain ⟨X, hX, -, hx⟩ := FCP.HeavyNonzero.exists_coord M
  obtain ⟨F', g1, g2, g3⟩ := enlarge hX f1 f2
  exact ⟨X p.1 p.2 g, ⟨F', g1, g2, g3 _ _ _ f3⟩, fun x => hx _ _ _ _⟩

/-- Kernels `Σ_i a_i(x) b_i(y)` with `a_i` polynomial and `b_i` continuous. -/
def Separated (k : Boson 2 → Boson 2 → ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (a b : ι → Boson 2 → ℝ), (∀ i, Poly (a i)) ∧ (∀ i, Continuous (b i)) ∧
  ∀ x y, k x y = ∑ i, a i x * b i y

theorem separated_one {a b : Boson 2 → ℝ} (ha : Poly a) (hb : Continuous b) : Separated fun x y => a x * b y :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => b, fun _ => ha, fun _ => hb, fun x y => by simp⟩

theorem separated_add {k l : Boson 2 → Boson 2 → ℝ} (hk : Separated k) (hl : Separated l) : Separated fun x y => k x y + l x y := by
  obtain ⟨ι, _, a, b, h1, h2, h3⟩ := hk
  obtain ⟨κ, _, c, d, h4, h5, h6⟩ := hl
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d, ?_, ?_, fun x y => ?_⟩
  · rintro (i | i); exacts [h1 i, h4 i]
  · rintro (i | i); exacts [h2 i, h5 i]
  · rw [Fintype.sum_sum_type]; exact congrArg₂ (· + ·) (h3 x y) (h6 x y)

theorem separated_mul {k l : Boson 2 → Boson 2 → ℝ} (hk : Separated k) (hl : Separated l) : Separated fun x y => k x y * l x y := by
  obtain ⟨ι, _, a, b, h1, h2, h3⟩ := hk
  obtain ⟨κ, _, c, d, h4, h5, h6⟩ := hl
  refine ⟨ι × κ, inferInstance, fun p x => a p.1 x * c p.2 x, fun p y => b p.1 y * d p.2 y, fun p => poly_mul (h1 _) (h4 _), fun p => (h2 _).mul (h5 _), fun x y => ?_⟩
  refine (congrArg₂ (· * ·) (h3 x y) (h6 x y)).trans ?_
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem separated_sum {κ : Type*} (s : Finset κ) {k : κ → Boson 2 → Boson 2 → ℝ} (hk : ∀ i ∈ s, Separated (k i)) : Separated fun x y => ∑ i ∈ s, k i x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, fun i => i.elim, fun i => i.elim, fun x y => by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact separated_add (hk i (Finset.mem_insert_self _ _)) (ih fun j hj => hk j (Finset.mem_insert_of_mem hj))

/-- **The smoothing kernel is separated.** -/
theorem separated_base (R : ℝ) (n : ℕ) : Separated fun x y => base R (x - y) ^ n := by
  have h1 : Separated fun x y => base R (x - y) := by
    have e : (fun x y : Boson 2 => base R (x - y)) = fun x y => 1 * 1 + ∑ p : Fin 9 × Fin 3, ((-(1 / R ^ 2) * (x p * x p)) * 1 + ((2 / R ^ 2 * x p) * y p + (-(1 / R ^ 2)) * (y p * y p))) := by
      funext x y
      have h2 : ‖x - y‖ ^ 2 = ∑ p : Fin 9 × Fin 3, (x p - y p) ^ 2 := EuclideanSpace.real_norm_sq_eq _
      unfold base
      rw [h2, Finset.sum_div, sub_eq_add_neg, one_mul, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun p _ => by ring)
    rw [e]
    have hc : ∀ p : Fin 9 × Fin 3, Continuous fun y : Boson 2 => y p := fun p => (EuclideanSpace.proj (𝕜 := ℝ) p : Boson 2 →L[ℝ] ℝ).continuous
    refine separated_add (separated_one (poly_const 1) continuous_const) (separated_sum _ fun p _ => separated_add ?_ (separated_add ?_ ?_))
    · exact separated_one (poly_mul (poly_const _) (poly_mul (poly_coord p) (poly_coord p))) continuous_const
    · exact separated_one (poly_mul (poly_const _) (poly_coord p)) (hc p)
    · exact separated_one (poly_const _) ((hc p).mul (hc p))
  induction n with
  | zero => simp only [pow_zero]; exact ⟨Unit, inferInstance, fun _ _ => 1, fun _ _ => 1, fun _ => poly_const 1, fun _ => continuous_const, fun x y => by simp⟩
  | succ n ih => simp only [pow_succ]; exact separated_mul ih h1
end Polynomials

/-- **The cut-off smoothing of a core function has finite type.** -/
theorem exists_smoothed {h : ℝ} (hh : 0 < h) (R t : ℝ) (n : ℕ) (φ : SmoothCore 2) :
    ∃ f ∈ fin, ∀ x, f x = (radialCutoff 2 h x : ℂ) • smooth R t n φ x := by
  obtain ⟨ι, _, a, b, ha, hb, hk⟩ := separated_base R n
  let v : ι → Fermion 2 := fun i => ∫ y, b i y • φ y
  have hint : ∀ i, Integrable fun y => b i y • φ y := fun i => ((hb i).smul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.smul_left
  choose f₀ hf₀ e₀ using fun i => exists_bump hh (v i)
  choose f₁ hf₁ e₁ using fun i => ha i (f₀ i) (hf₀ i)
  refine ⟨(((mass (Boson 2) R t n)⁻¹ : ℝ) : ℂ) • ∑ i, f₁ i, fin.smul_mem _ (fin.sum_mem fun i _ => hf₁ i), fun x => ?_⟩
  have h1 : ∫ y, base R (x - y) ^ n • φ y = ∑ i, a i x • v i := by
    have e : (fun y => base R (x - y) ^ n • φ y) = fun y => ∑ i, a i x • (b i y • φ y) := funext fun y => by
      rw [show base R (x - y) ^ n = ∑ i, a i x * b i y from hk x y, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
    have hi : ∀ i ∈ Finset.univ, Integrable fun y => a i x • (b i y • φ y) := fun i _ => (hint i).smul (a i x)
    rw [e, integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun i _ => integral_smul _ _
  have h2 : ((((mass (Boson 2) R t n)⁻¹ : ℝ) : ℂ) • ∑ i, f₁ i) x = (((mass (Boson 2) R t n)⁻¹ : ℝ) : ℂ) • ∑ i, f₁ i x := by
    have h3 : ∀ s : Finset ι, (∑ i ∈ s, f₁ i) x = ∑ i ∈ s, f₁ i x := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← h3]; rfl
  rw [h2]
  unfold smooth
  rw [h1, Complex.coe_smul, smul_comm (radialCutoff 2 h x : ℂ), Finset.smul_sum (r := (radialCutoff 2 h x : ℂ))]
  refine congrArg _ ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e₁, e₀, Complex.coe_smul, smul_comm]

#print axioms separated_base
#print axioms exists_smoothed
end
end FCP.FiniteCore
