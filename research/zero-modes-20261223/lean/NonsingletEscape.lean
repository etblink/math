import LocalAngularDomain
import ZeroModeInvariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSGM5E10OriginalFixedBallZeroMode

/-! LOCAL CANDIDATE, not qualified. For the original physical SU(2) model: in any bounded family of invariant core states, low energy
forces the part that is not rotation invariant out of every ball, uniformly over all rotation types. The proof uses local
compactness and no Casimir bound, so it gives no rate. It is not a spectral gap, says nothing about the rotation invariant part,
and does not assert that a zero mode exists. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.NonsingletEscape
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.CoreEstimate FCP.WeakRotation FCP.LocalAngularDomain
open FCP.BFSSGM5B FCP.BFSSGM5C FCP.BFSSGM5D FCP.BFSSGM5E1 FCP.BFSSGM5E5 FCP.BFSSGM5E7
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSSU2PhysicalDomainL6H5E8AY
open scoped NNReal

attribute [local irreducible] FCP.CoreRotation.rotation

/-- The charge of a cut-off function: `‖Q_α χ f‖ ≤ ‖Q_α f‖ + D ‖f‖` if `|χ| ≤ 1` and `|∇χ| ≤ D`. -/
theorem charge_cutoff_le {N : ℕ} (M : AlgebraData N) (α : SpinIndex) (χ : Boson N → ℝ)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (h1 : ∀ x, |χ x| ≤ 1) (D : ℝ) (hD : 0 ≤ D)
    (hDb : ∀ x, ‖cutoffGradient χ x‖ ≤ D) (f : SmoothCore N) :
    ‖coreToL2 (M.charge α (realCutoff χ hχ f))‖ ≤ ‖coreToL2 (M.charge α f)‖ + D * ‖coreToL2 f‖ := by
  let P : SmoothCore N := M.charge α (realCutoff χ hχ f) - realCutoff χ hχ (M.charge α f)
  have hP : ∀ x, ‖P x‖ ≤ D * ‖f x‖ := fun x => by
    have e : P x = (-Complex.I) • M.principalSymbol (Pi.single α 1) (cutoffGradient χ x) (f x) := by
      change M.charge α (realCutoff χ hχ f) x - (χ x : ℂ) • M.charge α f x = _
      rw [M.charge_realCutoff, add_sub_cancel_left]
    refine le_of_sq_le_sq ?_ (mul_nonneg hD (norm_nonneg _))
    rw [e, norm_smul, norm_neg, Complex.norm_I, one_mul, M.principalSymbol_unit_norm_sq _ (basisSpinor_unit α), mul_pow]
    have := pow_le_pow_left₀ (norm_nonneg _) (hDb x) 2
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg ‖f x‖), sq_nonneg ‖f x‖, sq_nonneg D,
      mul_nonneg (sq_nonneg D) (sq_nonneg ‖f x‖)]
  have hc : ‖coreToL2 (realCutoff χ hχ (M.charge α f))‖ ≤ 1 * ‖coreToL2 (M.charge α f)‖ :=
    coreNorm_mono 1 zero_le_one fun x => by
      change ‖(χ x : ℂ) • M.charge α f x‖ ≤ _
      rw [norm_smul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (h1 x) (norm_nonneg _)
  have e : M.charge α (realCutoff χ hχ f) = realCutoff χ hχ (M.charge α f) + P := (add_sub_cancel _ _).symm
  rw [e, map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (coreNorm_mono D hD hP))
  simpa only [one_mul] using hc

theorem radialWeight_le (f : SmoothCore 2) (S : ℝ) (hzero : ∀ x, f x ≠ 0 → ‖x‖ ≤ S) :
    ‖radialWeightedCore f‖ ^ 2 ≤ S * ‖coreToL2 f‖ ^ 2 := by
  rw [radialWeightedCore_norm_sq, coreRadialMoment, coreToL2_norm_sq, ← integral_const_mul]
  refine integral_mono (weighted_core_square_integrable _ continuous_norm f) ((coreNormSq_integrable f).const_mul S) fun x => ?_
  change ‖x‖ * ‖f x‖ ^ 2 ≤ S * ‖f x‖ ^ 2
  by_cases hx : f x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_right (hzero x hx) (sq_nonneg _)

theorem radialCutoff_gauge {M : AlgebraData 2} (G : M.GaugeData) (h : ℝ) (g : GaugeGroup 2) (x : Boson 2) :
    radialCutoff 2 h (G.boson g x) = radialCutoff 2 h x := by
  unfold radialCutoff
  rw [LinearIsometryEquiv.norm_map]

theorem radialCutoff_gradient_le {h : ℝ} (hh : 0 < h) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C)
    (x : Boson 2) : ‖cutoffGradient (radialCutoff 2 h) x‖ ≤ C * (2 * h) * (Real.sqrt (2 / h) + 1) := by
  rw [radialCutoff_gradient, norm_smul, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * h)]
  by_cases hx : ‖x‖ ≤ Real.sqrt (2 / h) + 1
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (hC _) (by positivity)) hx (norm_nonneg _) (by positivity)
  · have h2 : 2 / h < ‖x‖ ^ 2 := by
      have hr : Real.sqrt (2 / h) < ‖x‖ := by linarith [not_le.mp hx]
      have := pow_lt_pow_left₀ hr (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_lt_iff₀ hh] at h2
    rw [transition_deriv_zero_left (by linarith), norm_zero, zero_mul, zero_mul]
    positivity

/-- Norm of the native charge of a core state. -/
theorem nativeCharge_sq (M : AlgebraData 2) (G : M.GaugeData) (g : G.invariantCore) :
    ‖nativeCoreChargeValue M G g‖ ^ 2 = ∑ α, ‖coreToL2 (M.charge α g.val)‖ ^ 2 := by
  rw [charge_sum_sq, ← closedChargeCoreForm M G g]
  ring

theorem sum_sq_shift (a b : SpinIndex → ℝ) (K q E : ℝ) (hb : ∀ α, 0 ≤ b α)
    (h : ∀ α, b α ≤ a α + K) (hs : ∑ α, a α ^ 2 = 16 * q) (hq : q ≤ E) :
    ∑ α, b α ^ 2 ≤ 16 * (Real.sqrt (16 * E) + K) ^ 2 := by
  have each : ∀ α, b α ^ 2 ≤ (Real.sqrt (16 * E) + K) ^ 2 := fun α => by
    refine pow_le_pow_left₀ (hb α) ((h α).trans (add_le_add (Real.le_sqrt_of_sq_le ?_) le_rfl)) 2
    have h1 := Finset.single_le_sum (f := fun β => a β ^ 2) (fun β _ => sq_nonneg _) (Finset.mem_univ α)
    linarith
  refine (Finset.sum_le_sum fun α _ => each α).trans ?_
  simp

theorem gaugeCutoff_val (M : AlgebraData 2) (G : M.GaugeData) (χ : Boson 2 → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hg : ∀ g x, χ (G.boson g x) = χ x) (f : G.invariantCore) :
    (gaugeInvariantRealCutoff M G χ hχ hg f).val = realCutoff χ hχ f.val := rfl

/-- The sum over the sixteen charges of a cut-off state. -/
theorem charge_sum_cutoff_le {N : ℕ} (M : AlgebraData N) (χ : Boson N → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (h1 : ∀ x, |χ x| ≤ 1) (D : ℝ) (hD : 0 ≤ D) (hDb : ∀ x, ‖cutoffGradient χ x‖ ≤ D) (f : SmoothCore N) (B E : ℝ)
    (hB : ‖coreToL2 f‖ ≤ B) (hE : M.coreForm f ≤ E) :
    ∑ α, ‖coreToL2 (M.charge α (realCutoff χ hχ f))‖ ^ 2 ≤ 16 * (Real.sqrt (16 * E) + D * B) ^ 2 := by
  have k := fun α => charge_cutoff_le M α χ hχ h1 D hD hDb f
  have k2 : D * ‖coreToL2 f‖ ≤ D * B := mul_le_mul_of_nonneg_left hB hD
  have k3 := charge_sum_sq M f
  revert k k2 k3
  generalize D * ‖coreToL2 f‖ = c
  generalize D * B = K
  intro k k2 k3
  exact sum_sq_shift _ _ K _ E (fun _ => norm_nonneg _) (fun α => (k α).trans (by linarith)) k3 hE

theorem nativeCharge_cutoff_le (M : AlgebraData 2) (G : M.GaugeData) (χ : Boson 2 → ℝ)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hg : ∀ g x, χ (G.boson g x) = χ x) (h1 : ∀ x, |χ x| ≤ 1) (D : ℝ) (hD : 0 ≤ D)
    (hDb : ∀ x, ‖cutoffGradient χ x‖ ≤ D) (f : G.invariantCore) (B E : ℝ) (hB : ‖coreToL2 f.val‖ ≤ B)
    (hE : M.coreForm f.val ≤ E) :
    ‖nativeCoreChargeValue M G (gaugeInvariantRealCutoff M G χ hχ hg f)‖ ≤
      Real.sqrt (16 * (Real.sqrt (16 * E) + D * B) ^ 2) := by
  have r := charge_sum_cutoff_le M χ hχ h1 D hD hDb f.val B E hB hE
  have e := nativeCharge_sq M G (gaugeInvariantRealCutoff M G χ hχ hg f)
  rw [gaugeCutoff_val] at e
  rw [← e] at r
  exact Real.le_sqrt_of_sq_le r

theorem cutoff_norm_le (h : ℝ) (f : SmoothCore 2) :
    ‖coreToL2 (realCutoff (radialCutoff 2 h) (radialCutoff_smooth h) f)‖ ≤ ‖coreToL2 f‖ := by
  have := coreNorm_mono (f := realCutoff (radialCutoff 2 h) (radialCutoff_smooth h) f) (g := f) 1 zero_le_one fun x => by
    change ‖(radialCutoff 2 h x : ℂ) • f x‖ ≤ _
    rw [norm_smul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (radialCutoff_abs_le h x) (norm_nonneg _)
  rwa [one_mul] at this

theorem cutoff_weight_le {h : ℝ} (hh : 0 < h) (f : SmoothCore 2) (B : ℝ) (hB : ‖coreToL2 f‖ ≤ B) :
    ‖radialWeightedCore (realCutoff (radialCutoff 2 h) (radialCutoff_smooth h) f)‖ ≤ Real.sqrt (Real.sqrt (2 / h) * B ^ 2) := by
  refine Real.le_sqrt_of_sq_le ((radialWeight_le _ (Real.sqrt (2 / h)) fun x hx => ?_).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((cutoff_norm_le h f).trans hB) 2) (Real.sqrt_nonneg _)))
  refine radialCutoff_radius hh x fun h0 => hx ?_
  change (radialCutoff 2 h x : ℂ) • f x = 0
  rw [h0, Complex.ofReal_zero, zero_smul]

/-- The cut-off states of a sequence with bounded norm and energy are totally bounded. -/
theorem cutoff_totallyBounded (M : AlgebraData 2) (G : M.GaugeData) (h : ℝ) (hh : 0 < h) (f : ℕ → G.invariantCore) (B : ℝ)
    (hB : ∀ n, ‖coreToL2 (f n).val‖ ≤ B) (E : ℝ) (hE : ∀ n, M.coreForm (f n).val ≤ E) :
    TotallyBounded (Set.range fun n => coreToL2 (realCutoff (radialCutoff 2 h) (radialCutoff_smooth h) (f n).val)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨C, hC0, hC⟩ := transition_deriv_bound
  have hQ := fun n => nativeCharge_cutoff_le M G (radialCutoff 2 h) (radialCutoff_smooth h) (radialCutoff_gauge G h)
    (radialCutoff_abs_le h) _ (by positivity) (radialCutoff_gradient_le hh hC0 hC) (f n) B E (hB n) (hE n)
  have hW := fun n => cutoff_weight_le hh (f n).val B (hB n)
  have hN := fun n => (cutoff_norm_le h (f n).val).trans (hB n)
  exact weightedNativeGraph_totallyBounded M G
    (fun n _ => gaugeInvariantRealCutoff M G (radialCutoff 2 h) (radialCutoff_smooth h) (radialCutoff_gauge G h) (f n))
    _ _ _ ⟨B, hB0⟩ ⟨_, Real.sqrt_nonneg _⟩ ⟨_, Real.sqrt_nonneg _⟩
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) hN hQ hW

/-- **Sequences.** Bounded invariant core states with charge form tending to zero: the cut-off states become rotation invariant. -/
theorem nonsinglet_escape_seq (h : ℝ) (hh : 0 < h) (f : ℕ → pairedGaugeData.invariantCore) (B : ℝ)
    (hB : ∀ n, ‖coreToL2 (f n).val‖ ≤ B) (hq : Tendsto (fun n => pairedAlgebraData.coreForm (f n).val) atTop (𝓝 0)) :
    Tendsto (fun n => ‖coreToL2 (realCutoff (radialCutoff 2 h) (radialCutoff_smooth h) (f n).val) -
      pairedRotationHaarProjection (coreToL2 (realCutoff (radialCutoff 2 h) (radialCutoff_smooth h) (f n).val))‖)
      atTop (𝓝 0) := by
  let u : ℕ → FullL2 2 := fun n => coreToL2 (realCutoff (radialCutoff 2 h) (radialCutoff_smooth h) (f n).val)
  obtain ⟨E, hE⟩ := (Metric.isBounded_range_of_tendsto _ hq).exists_norm_le
  have tb := cutoff_totallyBounded pairedAlgebraData pairedGaugeData h hh f B hB E fun n =>
    (le_abs_self _).trans (hE _ (Set.mem_range_self n))
  have hcomp : IsCompact (closure (Set.range u)) := tb.closure.isCompact_of_isClosed isClosed_closure
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨v, -, ms, hms, hv⟩ := hcomp.tendsto_subseq fun n => subset_closure (Set.mem_range_self (ns n))
  refine ⟨ms, ?_⟩
  have hfix : pairedRotationHaarProjection v = v := by
    refine FCP.ZeroModeInvariance.group_fixed v fun i hi φ => ?_
    have a := bounded_weak_rotation pairedAlgebraData hi (fun n => (f n).val) B hB hq
      (realCutoff (radialCutoff 2 h) (radialCutoff_smooth h) φ)
    have b := (a.comp hns).comp hms.tendsto_atTop
    have c := (tendsto_const_nhds (x := coreToL2 (FCP.CoreRotation.rotation pairedAlgebraData i 8 φ))).inner (𝕜 := ℂ) hv
    refine tendsto_nhds_unique c (b.congr fun n => ?_)
    change inner ℂ (coreToL2 (FCP.CoreRotation.rotation pairedAlgebraData i 8 (realCutoff (radialCutoff 2 h)
      (radialCutoff_smooth h) φ))) (coreToL2 (f (ns (ms n))).val) = inner ℂ _ (u (ns (ms n)))
    rw [rotation_realCutoff pairedAlgebraData i 8 _ _ (radialCutoff_radial h), realCutoff_symmetric]
  have hl := (hv.sub ((pairedRotationHaarProjection.continuous.tendsto v).comp hv)).norm
  rw [hfix, sub_self, norm_zero] at hl
  exact hl

/-- **Uniform statement.** For every ball and every `ε` there is an energy below which every normalized invariant core state has
non-invariant part at most `ε` inside the cut-off, whatever its rotation types. -/
theorem nonsinglet_escape (h : ℝ) (hh : 0 < h) (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ f : pairedGaugeData.invariantCore, ‖coreToL2 f.val‖ ≤ 1 → pairedAlgebraData.coreForm f.val ≤ δ →
      ‖coreToL2 (realCutoff (radialCutoff 2 h) (radialCutoff_smooth h) f.val) -
        pairedRotationHaarProjection (coreToL2 (realCutoff (radialCutoff 2 h) (radialCutoff_smooth h) f.val))‖ < ε := by
  by_contra hcon
  push Not at hcon
  choose f h1 h2 h3 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hq : Tendsto (fun n => pairedAlgebraData.coreForm (f n).val) atTop (𝓝 0) :=
    squeeze_zero (fun n => pairedAlgebraData.coreForm_nonneg _) h2 tendsto_one_div_add_atTop_nhds_zero_nat
  exact absurd (ge_of_tendsto' (nonsinglet_escape_seq h hh f 1 h1 hq) h3) (not_le.mpr hε)

#print axioms charge_cutoff_le
#print axioms cutoff_totallyBounded
#print axioms nonsinglet_escape_seq
#print axioms nonsinglet_escape
end
end FCP.NonsingletEscape
