import FiniteCore
import ZeroModeInvariance

/-! LOCAL CANDIDATE, not qualified. Finite-type core functions are dense in the core, for the graph norm of all charges, and the approximation keeps gauge
invariance. Proof: `FiniteCore.exists_smoothed`, pointwise convergence with a uniform bound on a fixed ball, and dominated convergence. -/
set_option autoImplicit false

namespace FCP.Approximation
noncomputable section
open MeasureTheory Filter Topology Metric OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeakRotation FCP.KernelSmoothing FCP.FiniteCore FCP.ValleyForm FCP.ValleyBound

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

/-- A pointwise equivariant core function is gauge invariant. -/
theorem mem_invariantCore (f : SmoothCore 2) (hf : ∀ (g : GaugeGroup 2) (x : Boson 2), f ((G).boson g x) = (G).fermion g (f x)) : f ∈ (G).invariantCore := by
  change coreToL2 f ∈ (G).physicalSpace
  unfold AlgebraData.GaugeData.physicalSpace
  refine (Submodule.mem_iInf _).mpr fun g => ?_
  let v : FullL2 2 := coreToL2 f
  change (G).bosonPullback g v - (G).fiberAction g v = 0
  apply sub_eq_zero.mpr
  apply Lp.ext_iff.mpr
  have hb := Lp.coeFn_compMeasurePreserving v ((G).boson g).measurePreserving
  have hu := ContinuousLinearMap.coeFn_compLp ((G).fermion g).toContinuousLinearEquiv.toContinuousLinearMap v
  have ha := (coreToL2_ae f).comp_tendsto ((G).boson g).measurePreserving.quasiMeasurePreserving.tendsto_ae
  filter_upwards [hb, hu, ha, coreToL2_ae f] with X hXb hXu hXa hX
  calc
    (G).bosonPullback g v X = v ((G).boson g X) := hXb
    _ = f ((G).boson g X) := hXa
    _ = (G).fermion g (f X) := hf g X
    _ = (G).fermion g (v X) := congrArg ((G).fermion g) hX.symm
    _ = (G).fiberAction g v X := hXu.symm

/-- Dominated convergence on a ball. -/
theorem integral_tendsto_zero {F : ℕ → Boson 2 → ℝ} {ρ B : ℝ} (hc : ∀ n, Continuous (F n)) (h0 : ∀ n x, ρ < ‖x‖ → F n x = 0) (hB : ∀ n x, ‖F n x‖ ≤ B)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0)) : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (Boson 2))) (F := F) (f := fun _ => 0) ((closedBall (0 : Boson 2) ρ).indicator fun _ => B)
    (fun n => (hc n).aestronglyMeasurable) ((integrable_indicator_iff measurableSet_closedBall).mpr (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)))
    (fun n => Eventually.of_forall fun x => by
      by_cases hx : x ∈ closedBall (0 : Boson 2) ρ
      · rw [Set.indicator_of_mem hx]; exact hB n x
      · rw [Set.indicator_of_notMem hx, h0 n x (not_le.mp fun h => hx (mem_closedBall_zero_iff.mpr h)), norm_zero])
    (Eventually.of_forall hl)
  rwa [integral_zero] at h

/-- Potential and fermion field as a function of `x` and `f x`. -/
def theta (z : Boson 2 × Fermion 2) : ℝ := V z.1 * ‖z.2‖ ^ 2 + reOf (fieldTest z.1 z.2)

theorem theta_continuous_of {X Z : Type*} [TopologicalSpace X] [NormedAddCommGroup Z] {v : X → ℝ} {F : X → Z → ℂ} (hv : Continuous v)
    (hF : Continuous fun p : X × Z => F p.1 p.2) : Continuous fun p : X × Z => v p.1 * ‖p.2‖ ^ 2 + reOf (F p.1 p.2) :=
  ((hv.comp continuous_fst).mul (continuous_snd.norm.pow 2)).add (Complex.continuous_re.comp hF)

theorem theta_continuous : Continuous theta := theta_continuous_of V_continuous fieldTest_continuous

theorem theta_zero (x : Boson 2) {z : Fermion 2} (hz : z = 0) : theta (x, z) = 0 := by
  have h : fieldTest x z = 0 := by rw [hz]; exact fieldTest_zero x
  have h1 : ‖z‖ = 0 := norm_eq_zero.mpr hz
  have h2 : theta (x, z) = V x * ‖z‖ ^ 2 + reOf (fieldTest x z) := rfl
  have h3 : reOf 0 = 0 := Complex.zero_re
  rw [h2, h, h1, h3, zero_pow two_ne_zero, mul_zero, add_zero]

/-- A continuous function of `(x, z)` that vanishes at `z = 0`. -/
theorem joint_continuity {X Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [ProperSpace X] [ProperSpace Z] {Θ : X × Z → ℝ} (hΘ : Continuous Θ) (ρ B : ℝ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x z, ‖x‖ ≤ ρ → ‖z‖ ≤ B → ‖Θ (x, z)‖ ≤ C) ∧
      ∀ (x : X) (z : ℕ → Z), Tendsto z atTop (𝓝 0) → Tendsto (fun n => Θ (x, z n)) atTop (𝓝 (Θ (x, 0))) := by
  constructor
  · obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : X) ρ).prod (isCompact_closedBall (0 : Z) B)).exists_bound_of_continuousOn hΘ.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun x z hx hz => (hC (x, z) ⟨mem_closedBall_zero_iff.mpr hx, mem_closedBall_zero_iff.mpr hz⟩).trans (le_max_left _ _)⟩
  · exact fun x z hz => (hΘ.tendsto (x, 0)).comp (tendsto_const_nhds.prodMk_nhds hz)

theorem coreForm_theta (f : SmoothCore 2) : (M).coreForm f = 1 / 2 * (∫ x, kin f x) + ∫ x, theta (x, f x) := by
  have j1 := nice_volume (nice_kin f)
  have j2 : Integrable fun x => V x * ‖f x‖ ^ 2 := nice_volume (nice_mul_sq V_continuous f)
  have j3 : Integrable fun x => fieldFull f x := nice_volume (nice_fieldFull f)
  have j4 : Integrable fun x => fieldFull f x - fieldAlong (0 : Fin 3 → ℝ) f x := j3.sub (nice_volume (nice_fieldAlong _ f))
  have j5 : Integrable fun x => theta (x, f x) := j2.add j3
  rw [coreForm_density 0 f, ← integral_add (nice_volume (nice_density _ f)) j4, ← integral_const_mul, ← integral_add (j1.const_mul _) j5]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change 1 / 2 * kin f x + V x * ‖f x‖ ^ 2 + fieldAlong 0 f x + (fieldFull f x - fieldAlong 0 f x) = 1 / 2 * kin f x + (V x * ‖f x‖ ^ 2 + fieldFull f x)
  ring

/-- **Convergence in the graph norm** from bounded pointwise convergence of the functions and their first derivatives on a ball. -/
theorem graph_tendsto_zero {δ : ℕ → SmoothCore 2} {ρ B : ℝ} (h0 : ∀ n x, ρ < ‖x‖ → δ n x = 0) (hB : ∀ n x, ‖δ n x‖ ≤ B)
    (hl : ∀ x, Tendsto (fun n => δ n x) atTop (𝓝 0)) (hB' : ∀ n (p : SpaceIndex × ColorIndex 2) x, ‖coordinateDerivative p.1 p.2 (δ n) x‖ ≤ B)
    (hl' : ∀ (p : SpaceIndex × ColorIndex 2) x, Tendsto (fun n => coordinateDerivative p.1 p.2 (δ n) x) atTop (𝓝 0)) :
    Tendsto (fun n => coreToL2 (δ n)) atTop (𝓝 0) ∧ ∀ α, Tendsto (fun n => coreToL2 ((M).charge α (δ n))) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have h0' : ∀ n (p : SpaceIndex × ColorIndex 2) x, ρ < ‖x‖ → coordinateDerivative p.1 p.2 (δ n) x = 0 := fun n p x hx => by
    change fderiv ℝ (δ n) x (EuclideanSpace.single p 1) = 0
    have h1 : x ∉ tsupport (δ n) := fun h => by
      have h2 : tsupport (δ n) ⊆ closedBall (0 : Boson 2) ρ := closure_minimal (fun y hy => by
        by_contra h3
        exact hy (h0 n y (not_le.mp fun h => h3 (mem_closedBall_zero_iff.mpr h)))) isClosed_closedBall
      exact absurd (mem_closedBall_zero_iff.mp (h2 h)) (not_le.mpr hx)
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) h1]; rfl
  have sq0 : ∀ {f : ℕ → Fermion 2}, Tendsto f atTop (𝓝 0) → Tendsto (fun n => ‖f n‖ ^ 2) atTop (𝓝 0) := fun h => by
    have := h.norm.pow 2; rwa [norm_zero, zero_pow two_ne_zero] at this
  have sqB : ∀ v : Fermion 2, ‖v‖ ≤ B → ‖(‖v‖ ^ 2)‖ ≤ B ^ 2 := fun v h => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have i1 : Tendsto (fun n => ∫ x, ‖δ n x‖ ^ 2) atTop (𝓝 0) :=
    integral_tendsto_zero (ρ := ρ) (fun n => (nice_sq (δ n)).1) (fun n x hx => by rw [h0 n x hx]; simp) (fun n x => sqB _ (hB n x)) fun x => sq0 (hl x)
  have i2 : Tendsto (fun n => ∫ x, kin (δ n) x) atTop (𝓝 0) := by
    have e : ∀ n x, kin (δ n) x = ∑ p : SpaceIndex × ColorIndex 2, ‖coordinateDerivative p.1 p.2 (δ n) x‖ ^ 2 := fun n x => kin_eq (δ n) x
    refine integral_tendsto_zero (ρ := ρ) (B := ∑ _p : SpaceIndex × ColorIndex 2, B ^ 2) (fun n => (nice_kin (δ n)).1) (fun n x hx => ?_) (fun n x => ?_) fun x => ?_
    · rw [e]; exact Finset.sum_eq_zero fun p _ => by rw [h0' n p x hx]; simp
    · rw [e]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => sqB _ (hB' n p x))
    · have h := tendsto_finsetSum (Finset.univ : Finset (SpaceIndex × ColorIndex 2)) fun p _ => sq0 (hl' p x)
      rw [Finset.sum_const_zero] at h
      exact h.congr fun n => (e n x).symm
  -- potential and fermion field
  obtain ⟨⟨C, hC0, hC⟩, hlim⟩ := joint_continuity theta_continuous ρ B
  have i3 : Tendsto (fun n => ∫ x, theta (x, δ n x)) atTop (𝓝 0) := by
    refine integral_tendsto_zero (ρ := ρ) (B := C) (fun n => theta_continuous.comp (continuous_id.prodMk (δ n).continuous))
      (fun n x hx => theta_zero x (h0 n x hx)) (fun n x => ?_) fun x => ?_
    · by_cases hx : ‖x‖ ≤ ρ
      · exact hC _ _ hx (hB n x)
      · rw [theta_zero x (h0 n x (not_le.mp hx)), norm_zero]; exact hC0
    · have h := hlim x _ (hl x)
      rwa [theta_zero x rfl] at h
  have hq : Tendsto (fun n => (M).coreForm (δ n)) atTop (𝓝 0) := by
    have h := (i2.const_mul (1 / 2)).add i3
    rw [mul_zero, add_zero] at h
    exact h.congr fun n => (coreForm_theta (δ n)).symm
  have root : ∀ {f : ℕ → FullL2 2}, Tendsto (fun n => ‖f n‖ ^ 2) atTop (𝓝 0) → Tendsto f atTop (𝓝 0) := fun h => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := h.sqrt
    rw [Real.sqrt_zero] at this
    exact this.congr fun n => Real.sqrt_sq (norm_nonneg _)
  refine ⟨root (i1.congr fun n => (coreToL2_norm_sq _).symm), fun α => root ?_⟩
  have h16 := hq.const_mul 16
  rw [mul_zero] at h16
  refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) h16
  have h := Finset.single_le_sum (f := fun α : SpinIndex => ‖coreToL2 ((M).charge α (δ n))‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ α)
  have h2 : (M).coreForm (δ n) = 1 / 16 * ∑ α : SpinIndex, ‖coreToL2 ((M).charge α (δ n))‖ ^ 2 := rfl
  rw [h2]; linarith

/-- **Density of finite-type functions**, in `L²` and in every charge, preserving gauge invariance. -/
theorem exists_approximation (φ : SmoothCore 2) : ∃ ψ : ℕ → SmoothCore 2, (∀ n, ψ n ∈ fin) ∧ (φ ∈ (G).invariantCore → ∀ n, ψ n ∈ (G).invariantCore) ∧
    Tendsto (fun n => coreToL2 (ψ n)) atTop (𝓝 (coreToL2 φ)) ∧ ∀ α, Tendsto (fun n => coreToL2 ((M).charge α (ψ n))) atTop (𝓝 (coreToL2 ((M).charge α φ))) := by
  obtain ⟨r₀, hr₀, hsupp₀⟩ := core_bounded_support φ
  set r := r₀ + 1 with hr
  have hr1 : 0 < r := by positivity
  have hsupp : ∀ x, φ x ≠ 0 → ‖x‖ ≤ r := fun x hx => (hsupp₀ x hx).trans (by linarith)
  set h := 1 / r ^ 2 with hh
  have hh0 : 0 < h := by positivity
  set ρ := √(2 / h) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set t := ρ + r with ht
  have ht0 : 0 < t := by positivity
  have htR : t < t + 1 := lt_add_one t
  let χ : Boson 2 → ℝ := radialCutoff 2 h
  have hχ := radialCutoff_smooth (N := 2) h
  have hχ1 : ∀ x, ‖x‖ ≤ r → χ x = 1 := fun x hx => radialCutoff_one (by
    rw [hh, one_div, inv_mul_le_iff₀ (by positivity), mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hχρ : ∀ x, ρ < ‖x‖ → χ x = 0 := fun x hx => by
    by_contra h0; exact absurd (radialCutoff_radius hh0 x h0) (not_le.mpr hx)
  have hχφ : ∀ x, (χ x : ℂ) • φ x = φ x := fun x => by
    by_cases h0 : φ x = 0
    · rw [h0, smul_zero]
    · rw [hχ1 x (hsupp x h0), Complex.ofReal_one, one_smul]
  choose ψ hψ1 hψ2 using fun n => exists_smoothed hh0 (t + 1) t n φ
  -- the derivatives of `φ`
  let d : SpaceIndex × ColorIndex 2 → SmoothCore 2 := fun p => coordinateDerivative p.1 p.2 φ
  have hd : ∀ p, (fun y => fderiv ℝ φ y (EuclideanSpace.single p 1)) = d p := fun p => rfl
  have hdsupp : ∀ p x, d p x ≠ 0 → ‖x‖ ≤ r := fun p x hx => by
    by_contra h1
    refine hx ?_
    change fderiv ℝ φ x (EuclideanSpace.single p 1) = 0
    have h2 : x ∉ tsupport φ := fun h3 => h1 (mem_closedBall_zero_iff.mp ((closure_minimal (fun y hy => mem_closedBall_zero_iff.mpr (hsupp y hy)) isClosed_closedBall :
      tsupport φ ⊆ closedBall (0 : Boson 2) r) h3))
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) h2]; rfl
  have hbd : ∀ f : SmoothCore 2, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := fun f => by
    obtain ⟨B, hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩
  obtain ⟨B₀, hB₀, hφB⟩ := hbd φ
  choose B₁ hB₁ hdB using fun p => hbd (d p)
  have hgc : Continuous (cutoffGradient χ) := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Boson 2) ρ).exists_bound_of_continuousOn hgc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self hρ0))
  -- derivative of `ψ n`
  have hψd : ∀ n (p : SpaceIndex × ColorIndex 2) x, coordinateDerivative p.1 p.2 (ψ n) x =
      (χ x : ℂ) • smooth (t + 1) t n (d p) x + (cutoffGradient χ x p : ℂ) • smooth (t + 1) t n φ x := fun n p x => by
    obtain ⟨h1, h2⟩ := smooth_fderiv (t + 1) t n φ.hasCompactSupport (φ.contDiff.of_le (by simp)) x
    have h3 : HasFDerivAt (fun y => (χ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ χ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hχ.differentiable (by simp) x).hasFDerivAt
    have h5 := ((h3.smul h1.hasFDerivAt).congr_of_eventuallyEq (f₁ := (ψ n : Boson 2 → Fermion 2)) (Eventually.of_forall fun y => hψ2 n y)).fderiv
    change fderiv ℝ (ψ n) x (EuclideanSpace.single p 1) = _
    rw [h5]
    change (χ x : ℂ) • fderiv ℝ (smooth (t + 1) t n φ) x (EuclideanSpace.single p 1) + ((fderiv ℝ χ x (EuclideanSpace.single p 1) : ℝ) : ℂ) • smooth (t + 1) t n φ x = _
    rw [h2, hd]; rfl
  have hφd : ∀ (p : SpaceIndex × ColorIndex 2) x, d p x = (χ x : ℂ) • d p x + (cutoffGradient χ x p : ℂ) • φ x := fun p x => by
    have h1 : realCutoff χ hχ φ = φ := DFunLike.ext _ _ hχφ
    have h2 := FCP.CoreEstimate.coordinateDerivative_realCutoff χ hχ p.1 p.2 φ x
    rw [h1] at h2; exact h2
  let δ : ℕ → SmoothCore 2 := fun n => ψ n - φ
  have hδ : ∀ n x, δ n x = ψ n x - φ x := fun _ _ => rfl
  have hδd : ∀ n (p : SpaceIndex × ColorIndex 2) x, coordinateDerivative p.1 p.2 (δ n) x = coordinateDerivative p.1 p.2 (ψ n) x - d p x := fun n p x => by
    have h1 : coordinateDerivative p.1 p.2 (δ n) = coordinateDerivative p.1 p.2 (ψ n) - d p := map_sub _ _ _
    rw [h1]; rfl
  have hφ0 : ∀ (f : SmoothCore 2), (∀ x, f x ≠ 0 → ‖x‖ ≤ r) → ∀ x, ρ < ‖x‖ → f x = 0 := fun f hf x hx => by
    by_contra h0
    have h1 := hχ1 x (hf x h0)
    rw [hχρ x hx] at h1
    exact zero_ne_one h1
  have hχn : ∀ x, ‖(χ x : ℂ)‖ ≤ 1 := fun x => by rw [Complex.norm_real]; exact radialCutoff_abs_le h x
  have hδ0 : ∀ n x, ρ < ‖x‖ → δ n x = 0 := fun n x hx => by
    rw [hδ, hψ2, hφ0 φ hsupp x hx, show radialCutoff 2 h x = 0 from hχρ x hx, Complex.ofReal_zero, zero_smul, sub_zero]
  have hgrad : ∀ (p : SpaceIndex × ColorIndex 2) x, ‖x‖ ≤ ρ → ‖(cutoffGradient χ x p : ℂ)‖ ≤ C := fun p x hx => by
    rw [Complex.norm_real]; exact (PiLp.norm_apply_le (cutoffGradient χ x) p).trans (hC x (mem_closedBall_zero_iff.mpr hx))
  have hle : ∀ x, ‖x‖ ≤ ρ → ∀ n, ‖smooth (t + 1) t n φ x‖ ≤ B₀ := fun x hx n => smooth_bound (le_refl _) ht0 htR hsupp hφB hx n
  have hled : ∀ p x, ‖x‖ ≤ ρ → ∀ n, ‖smooth (t + 1) t n (d p) x‖ ≤ B₁ p := fun p x hx n => smooth_bound (le_refl _) ht0 htR (hdsupp p) (hdB p) hx n
  have hS : 0 ≤ ∑ p, B₁ p := Finset.sum_nonneg fun p _ => hB₁ p
  have hp1 : ∀ p, B₁ p ≤ ∑ p, B₁ p := fun p => Finset.single_le_sum (fun p _ => hB₁ p) (Finset.mem_univ p)
  have hδd0 : ∀ n (p : SpaceIndex × ColorIndex 2) x, ρ < ‖x‖ → coordinateDerivative p.1 p.2 (δ n) x = 0 := fun n p x hx => by
    change fderiv ℝ (δ n) x (EuclideanSpace.single p 1) = 0
    have h1 : x ∉ tsupport (δ n) := fun h2 => by
      have h3 : tsupport (δ n) ⊆ closedBall (0 : Boson 2) ρ := closure_minimal (fun y hy => by
        by_contra h3
        exact hy (hδ0 n y (not_le.mp fun h => h3 (mem_closedBall_zero_iff.mpr h)))) isClosed_closedBall
      exact absurd (mem_closedBall_zero_iff.mp (h3 h2)) (not_le.mpr hx)
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) h1]; rfl
  obtain ⟨c1, c2⟩ := graph_tendsto_zero (δ := δ) (ρ := ρ) (B := 2 * B₀ + 2 * ∑ p, B₁ p + C * B₀) hδ0 (fun n x => by
    by_cases hx : ‖x‖ ≤ ρ
    · rw [hδ, hψ2]
      have h1 : ‖(radialCutoff 2 h x : ℂ) • smooth (t + 1) t n φ x‖ ≤ 1 * B₀ := by
        rw [norm_smul]; exact mul_le_mul (hχn x) (hle x hx n) (norm_nonneg _) zero_le_one
      have h2 := norm_sub_le ((radialCutoff 2 h x : ℂ) • smooth (t + 1) t n φ x) (φ x)
      linarith [hφB x, mul_nonneg hC0 hB₀]
    · rw [hδ0 n x (not_le.mp hx), norm_zero]; positivity) (fun x => by
    by_cases hx : ‖x‖ ≤ ρ
    · have h1 := (smooth_tendsto (le_refl _) ht0 htR φ.continuous hsupp hx).const_smul (χ x : ℂ)
      rw [hχφ] at h1
      have h2 := h1.sub_const (φ x)
      rw [sub_self] at h2
      exact h2.congr fun n => by rw [hδ, hψ2]
    · exact tendsto_const_nhds.congr fun n => (hδ0 n x (not_le.mp hx)).symm) (fun n p x => by
    by_cases hx : ‖x‖ ≤ ρ
    · rw [hδd, hψd]
      have h1 : ‖(χ x : ℂ) • smooth (t + 1) t n (d p) x‖ ≤ 1 * B₁ p := by
        rw [norm_smul]; exact mul_le_mul (hχn x) (hled p x hx n) (norm_nonneg _) zero_le_one
      have h2 : ‖(cutoffGradient χ x p : ℂ) • smooth (t + 1) t n φ x‖ ≤ C * B₀ := by
        rw [norm_smul]; exact mul_le_mul (hgrad p x hx) (hle x hx n) (norm_nonneg _) hC0
      have h3 := norm_sub_le ((χ x : ℂ) • smooth (t + 1) t n (d p) x + (cutoffGradient χ x p : ℂ) • smooth (t + 1) t n φ x) (d p x)
      have h4 := norm_add_le ((χ x : ℂ) • smooth (t + 1) t n (d p) x) ((cutoffGradient χ x p : ℂ) • smooth (t + 1) t n φ x)
      linarith [hdB p x, hp1 p]
    · rw [hδd0 n p x (not_le.mp hx), norm_zero]; positivity) (fun p x => by
    by_cases hx : ‖x‖ ≤ ρ
    · have h1 := ((smooth_tendsto (le_refl _) ht0 htR (d p).continuous (hdsupp p) hx).const_smul (χ x : ℂ)).add
        ((smooth_tendsto (le_refl _) ht0 htR φ.continuous hsupp hx).const_smul (cutoffGradient χ x p : ℂ))
      rw [← hφd] at h1
      have h2 := h1.sub_const (d p x)
      rw [sub_self] at h2
      exact h2.congr fun n => by rw [hδd, hψd]
    · exact tendsto_const_nhds.congr fun n => (hδd0 n p x (not_le.mp hx)).symm)
  have back : ∀ (L : SmoothCore 2 →ₗ[ℂ] FullL2 2), Tendsto (fun n => L (δ n)) atTop (𝓝 0) → Tendsto (fun n => L (ψ n)) atTop (𝓝 (L φ)) := fun L hL => by
    have h1 := hL.add_const (L φ)
    rw [zero_add] at h1
    exact h1.congr fun n => by rw [← map_add]; exact congrArg L (sub_add_cancel _ _)
  refine ⟨ψ, hψ1, fun hinv n => mem_invariantCore _ fun g x => ?_, back coreToL2 c1, fun α => back (coreToL2.comp ((M).charge α)) (c2 α)⟩
  have h1 : ∀ y, φ ((G).boson g y) = ((G).fermion g).toContinuousLinearEquiv.restrictScalars ℝ (φ y) := fun y => (G).invariantCore_equivariant ⟨φ, hinv⟩ g y
  rw [hψ2, hψ2, smooth_equivariant (t + 1) t n ((G).boson g) _ h1]
  have h2 : radialCutoff 2 h ((G).boson g x) = radialCutoff 2 h x := by unfold radialCutoff; rw [LinearIsometryEquiv.norm_map]
  rw [h2]
  exact (map_smul ((G).fermion g) (radialCutoff 2 h x : ℂ) _).symm

#print axioms graph_tendsto_zero
#print axioms exists_approximation
end
end FCP.Approximation
