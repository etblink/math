import FrozenGap

/-! LOCAL CANDIDATE, not qualified. Mathlib only. Obligation D1b of `PROOF_OBLIGATION_ODD`, the measure theory.

`Y = ℝ^ι`. The oscillator acts on the coordinates `i` with `p i`; the others are parameters. If for every value of the parameters the component in the lowest level vanishes, then
`∫ |f|² ≤ Σ_j ∫ |n_j f|² + (C/ω) Σ_{p i} ∫ |∂_i f + ω y_i f|²`. -/
set_option autoImplicit false

namespace FCP.FibreGap
noncomputable section
open MeasureTheory Real FCP.GaussianGap FCP.FrozenGap
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]

/-- Oscillator coordinates and parameters. -/
abbrev Osc := EuclideanSpace ℝ {i // p i}
abbrev Par := EuclideanSpace ℝ {i // ¬p i}

/-- All coordinates together. -/
def join (q : Osc p × Par p) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => if h : p i then q.1 ⟨i, h⟩ else q.2 ⟨i, h⟩

omit [Fintype ι] [DecidableEq ι] in
theorem join_osc (q : Osc p × Par p) (i : {i // p i}) : join p q i.1 = q.1 i := by
  change (if h : p i.1 then q.1 ⟨i.1, h⟩ else q.2 ⟨i.1, h⟩) = _
  rw [dite_eq_left i.2]

omit [DecidableEq ι] in
theorem join_preserving : MeasurePreserving (join p) := by
  have h1 := (volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) p).symm
  have h2 : MeasurePreserving (Prod.map (WithLp.ofLp : Osc p → _) (WithLp.ofLp : Par p → _)) := (PiLp.volume_preserving_ofLp {i // p i}).prod (PiLp.volume_preserving_ofLp {i // ¬p i})
  exact (PiLp.volume_preserving_toLp ι).comp (h1.comp h2)

omit [Fintype ι] [DecidableEq ι] in
theorem join_continuous : Continuous (join p) := by
  unfold join
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : p i
  · simp only [dite_eq_left h]; fun_prop
  · simp only [dite_eq_right h]; fun_prop

omit [DecidableEq ι] in
theorem join_isometry (s : Par p) : ∀ z z' : Osc p, ‖join p (z, s) - join p (z', s)‖ = ‖z - z'‖ := fun z z' => by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Fintype.sum_subtype_add_sum_subtype p]
  have h1 : ∑ i : {i // ¬p i}, (join p (z, s) - join p (z', s)) i.1 ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
    change ((if h : p i.1 then z ⟨i.1, h⟩ else s ⟨i.1, h⟩) - (if h : p i.1 then z' ⟨i.1, h⟩ else s ⟨i.1, h⟩)) ^ 2 = 0
    rw [dite_eq_right i.2, dite_eq_right i.2, sub_self]; norm_num
  rw [h1, add_zero]
  exact Finset.sum_congr rfl fun i _ => by
    change (join p (z, s) i.1 - join p (z', s) i.1) ^ 2 = (z i - z' i) ^ 2
    rw [join_osc, join_osc]

/-- The coordinate vectors of the oscillator. -/
def incl : Osc p →L[ℝ] EuclideanSpace ℝ ι := LinearMap.toContinuousLinearMap
  { toFun := fun z => join p (z, 0)
    map_add' := fun z z' => by
      ext i; change (if h : p i then (z + z') ⟨i, h⟩ else (0 : Par p) ⟨i, h⟩) = (if h : p i then z ⟨i, h⟩ else (0 : Par p) ⟨i, h⟩) + (if h : p i then z' ⟨i, h⟩ else (0 : Par p) ⟨i, h⟩)
      split_ifs <;> simp
    map_smul' := fun t z => by
      ext i; change (if h : p i then (t • z) ⟨i, h⟩ else (0 : Par p) ⟨i, h⟩) = t * (if h : p i then z ⟨i, h⟩ else (0 : Par p) ⟨i, h⟩)
      split_ifs <;> simp }

omit [DecidableEq ι] in
theorem join_eq (z : Osc p) (s : Par p) : join p (z, s) = incl p z + join p (0, s) := by
  ext i
  change (if h : p i then z ⟨i, h⟩ else s ⟨i, h⟩) = (if h : p i then z ⟨i, h⟩ else (0 : Par p) ⟨i, h⟩) + (if h : p i then (0 : Osc p) ⟨i, h⟩ else s ⟨i, h⟩)
  split_ifs <;> simp

theorem incl_single (i : {i // p i}) : incl p (EuclideanSpace.single i 1) = EuclideanSpace.single i.1 1 := by
  ext j
  change (if h : p j then (EuclideanSpace.single i (1 : ℝ) : Osc p) ⟨j, h⟩ else (0 : Par p) ⟨j, h⟩) = (EuclideanSpace.single i.1 (1 : ℝ) : EuclideanSpace ℝ ι) j
  by_cases h : p j
  · rw [dite_eq_left h, PiLp.single_apply, PiLp.single_apply]; simp only [Subtype.ext_iff]
  · rw [dite_eq_right h, PiLp.single_apply, ite_eq_right (fun h1 : j = i.1 => h (h1 ▸ i.2))]; rfl

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- The operator norm is at most the Hilbert-Schmidt norm. -/
theorem opNorm_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ] (L : EuclideanSpace ℝ κ →L[ℝ] F) : ‖L‖ ^ 2 ≤ ∑ i, ‖L (EuclideanSpace.single i 1)‖ ^ 2 := by
  have h : ‖L‖ ≤ √(∑ i, ‖L (EuclideanSpace.single i 1)‖ ^ 2) := by
    refine L.opNorm_le_bound (sqrt_nonneg _) fun v => ?_
    have hv : v = ∑ i, v i • (EuclideanSpace.single i 1 : EuclideanSpace ℝ κ) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro h1; exact absurd (Finset.mem_univ _) h1
    calc ‖L v‖ = ‖∑ i, v i • L (EuclideanSpace.single i 1)‖ := by conv_lhs => rw [hv, map_sum]; simp only [map_smul]
      _ ≤ ∑ i, |v i| * ‖L (EuclideanSpace.single i 1)‖ := (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]))
      _ ≤ √(∑ i, |v i| ^ 2) * √(∑ i, ‖L (EuclideanSpace.single i 1)‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = _ := by rw [mul_comm]; congr 1; rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs]
  calc ‖L‖ ^ 2 ≤ √(∑ i, ‖L (EuclideanSpace.single i 1)‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

omit [DecidableEq ι] in
/-- Integration over the oscillator first. -/
theorem integral_join {φ : EuclideanSpace ℝ ι → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun s => ∫ z, φ (join p (z, s))) ∧ ∫ y, φ y = ∫ s, ∫ z, φ (join p (z, s)) := by
  have h1 : Integrable φ := hφ.integrable_of_hasCompactSupport hs
  have h2 : Integrable fun q => φ (join p q) := (join_preserving p).integrable_comp_of_integrable h1
  refine ⟨h2.integral_prod_right, ?_⟩
  rw [← (join_preserving p).map_eq, integral_map (join_preserving p).measurable.aemeasurable hφ.aestronglyMeasurable, Measure.volume_eq_prod, integral_prod_symm _ h2]

/-- **Gap with parameters.** -/
theorem fibre_gap {k : ℕ} {n : Fin k → F →L[ℝ] F} (hid : ∀ j y, n j (n j y) = n j y) (hsym : ∀ j x y, inner ℝ (n j x) y = inner ℝ x (n j y)) (hc : ∀ i j y, n i (n j y) = n j (n i y)) (l : List (Fin k))
    {f : EuclideanSpace ℝ ι → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {ω : ℝ} (hω : 0 < ω) (h0 : ∀ s, empty n l (∫ z : Osc p, g ω z • f (join p (z, s))) = 0) :
    ∫ y, ‖f y‖ ^ 2 ≤ (l.map fun j => ∫ y, ‖n j (f y)‖ ^ 2).sum + C (Osc p) / ω * ∑ i : {i // p i}, ∫ y, ‖fderiv ℝ f y (EuclideanSpace.single i.1 1) + (ω * y i.1) • f y‖ ^ 2 := by
  let D : {i // p i} → EuclideanSpace ℝ ι → F := fun i y => fderiv ℝ f y (EuclideanSpace.single i.1 1) + (ω * y i.1) • f y
  have Dc : ∀ i, Continuous (D i) := fun i => ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).add ((continuous_const.mul (by fun_prop)).smul hf.continuous)
  have Ds : ∀ i, HasCompactSupport fun y => ‖D i y‖ ^ 2 := fun i => HasCompactSupport.intro (hs.union (hs.fderiv (𝕜 := ℝ))) fun y hy => by
    rw [Set.mem_union, not_or] at hy
    have h1 : f y = 0 := image_eq_zero_of_notMem_tsupport hy.1
    have h2 : fderiv ℝ f y = 0 := image_eq_zero_of_notMem_tsupport hy.2
    simp [D, h1, h2]
  have nc : ∀ T : F →L[ℝ] F, Continuous (fun y => ‖T (f y)‖ ^ 2) ∧ HasCompactSupport fun y => ‖T (f y)‖ ^ 2 := fun T => ⟨(T.continuous.comp hf.continuous).norm.pow 2, hs.comp_left (g := fun v : F => ‖T v‖ ^ 2) (by simp)⟩
  -- one fibre
  have fib : ∀ s, ∫ z, ‖f (join p (z, s))‖ ^ 2 ≤ (l.map fun j => ∫ z, ‖n j (f (join p (z, s)))‖ ^ 2).sum + C (Osc p) / ω * ∑ i : {i // p i}, ∫ z, ‖D i (join p (z, s))‖ ^ 2 := fun s => by
    let u : Osc p → F := fun z => f (join p (z, s))
    have e : u = fun z => f (incl p z + join p (0, s)) := funext fun z => by change f _ = _; rw [join_eq]
    have hu : ContDiff ℝ 1 u := by rw [e]; exact hf.comp ((incl p).contDiff.add contDiff_const)
    have iso : Topology.IsClosedEmbedding fun z : Osc p => join p (z, s) := (Isometry.of_dist_eq fun z z' => by rw [dist_eq_norm, dist_eq_norm, join_isometry]).isClosedEmbedding
    have hus : HasCompactSupport u := hs.comp_isClosedEmbedding iso
    have h1 := no_lowest hid hsym hc l hu hus hω (h0 s)
    refine h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by unfold C; positivity)) _)
    have du : ∀ z v, fderiv ℝ u z v = fderiv ℝ f (join p (z, s)) (incl p v) := fun z v => by
      have h2 : HasFDerivAt u ((fderiv ℝ f (join p (z, s))).comp (incl p)) z := by
        have h3 : HasFDerivAt (fun z => incl p z + join p (0, s)) (incl p) z := (incl p).hasFDerivAt.add_const _
        have h5 : HasFDerivAt f (fderiv ℝ f (join p (z, s))) (incl p z + join p (0, s)) := by rw [← join_eq]; exact (hf.differentiable one_ne_zero _).hasFDerivAt
        rw [e]; exact h5.comp z h3
      rw [h2.fderiv]; rfl
    have low : ∀ z, ‖lower ω u z‖ ^ 2 ≤ ∑ i : {i // p i}, ‖D i (join p (z, s))‖ ^ 2 := fun z => by
      refine (opNorm_sq_le _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      have h3 : lower ω u z (EuclideanSpace.single i 1) = D i (join p (z, s)) := by
        have h4 : inner ℝ z (EuclideanSpace.single i (1 : ℝ)) = z i := by simp [PiLp.inner_apply, PiLp.single_apply]
        change fderiv ℝ u z _ + (ω * inner ℝ z (EuclideanSpace.single i (1 : ℝ))) • u z = _
        rw [du, incl_single, h4]
        change _ = fderiv ℝ f (join p (z, s)) (EuclideanSpace.single i.1 1) + (ω * join p (z, s) i.1) • f (join p (z, s))
        rw [join_osc]
      rw [h3]
    have Di : ∀ i, Integrable fun z => ‖D i (join p (z, s))‖ ^ 2 := fun i => (((Dc i).norm.pow 2).comp iso.continuous).integrable_of_hasCompactSupport ((Ds i).comp_isClosedEmbedding iso)
    rw [← integral_finsetSum _ fun i _ => Di i]
    exact integral_mono (lower_integrable hu hus ω) (integrable_finsetSum _ fun i _ => Di i) low
  -- integrate over the parameters
  have a0 := integral_join p (nc 1).1 (nc 1).2
  have aD : ∀ i, Integrable (fun s => ∫ z, ‖D i (join p (z, s))‖ ^ 2) ∧ ∫ y, ‖D i y‖ ^ 2 = ∫ s, ∫ z, ‖D i (join p (z, s))‖ ^ 2 := fun i => integral_join p ((Dc i).norm.pow 2) (Ds i)
  have an := fun j => integral_join p (nc (n j)).1 (nc (n j)).2
  have ln : ∀ l : List (Fin k), Integrable (fun s => (l.map fun j => ∫ z, ‖n j (f (join p (z, s)))‖ ^ 2).sum) ∧ ∫ s, (l.map fun j => ∫ z, ‖n j (f (join p (z, s)))‖ ^ 2).sum = (l.map fun j => ∫ y, ‖n j (f y)‖ ^ 2).sum := fun l => by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ⟨(an j).1.add ih.1, by rw [integral_add (an j).1 ih.1, ih.2, (an j).2]⟩
  have iD : Integrable fun s => C (Osc p) / ω * ∑ i : {i // p i}, ∫ z, ‖D i (join p (z, s))‖ ^ 2 := (integrable_finsetSum _ fun i _ => (aD i).1).const_mul _
  calc ∫ y, ‖f y‖ ^ 2 = ∫ s, ∫ z, ‖f (join p (z, s))‖ ^ 2 := a0.2
    _ ≤ ∫ s, ((l.map fun j => ∫ z, ‖n j (f (join p (z, s)))‖ ^ 2).sum + C (Osc p) / ω * ∑ i : {i // p i}, ∫ z, ‖D i (join p (z, s))‖ ^ 2) := integral_mono a0.1 ((ln l).1.add iD) fib
    _ = _ := by
      rw [integral_add (ln l).1 iD, (ln l).2, integral_const_mul, integral_finsetSum _ fun i _ => (aD i).1]
      congr 2
      exact Finset.sum_congr rfl fun i _ => (aD i).2.symm

#print axioms join_preserving
#print axioms fibre_gap
end
end FCP.FibreGap
