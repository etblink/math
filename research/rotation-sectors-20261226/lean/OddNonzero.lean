import OddTurn
import OddSpectrum

/-! LOCAL CANDIDATE, not qualified. Witness for `OddSpace.oddPhysical`, last part, and the spectral statement with the witness included.

`odd_ne_bot`: there are nonzero gauge-invariant core functions of odd type. The one exhibited is `v_8 + i v_7`, of type `(1,0,0,0)`. `odd_infinite`: the space is infinite-dimensional, because multiplication by `√(1+‖x‖²)` maps it to itself and has no eigenvector there. `odd_levels`: infinitely many eigenvalues. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.OddNonzero
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.WeakRotation FCP.BFSSSU2GaugeG1A Polynomial FCP.OddFamily FCP.OddSpace FCP.TypeStates FCP.VectorFamily FCP.SliceTypeBound FCP.FormSpectrum FCP.HeavySpectrum FCP.OriginalEigenvectors FCP.PhysicalSpectrum FCP.AngularCutoff

local notation "M" => pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

/-- The point where the function is evaluated. -/
def pt : B := EuclideanSpace.single ((8 : Fin 9), (0 : Fin 3)) (1 / 2) + EuclideanSpace.single ((0 : Fin 9), (1 : Fin 3)) (1 / 2)

theorem pt_apply (j : Fin 9) (c : Fin 3) : pt (j, c) = (if j = 8 ∧ c = 0 then 1 / 2 else 0) + if j = 0 ∧ c = 1 then 1 / 2 else 0 := by
  unfold pt
  rw [PiLp.add_apply, PiLp.single_apply, PiLp.single_apply]
  simp only [Prod.mk.injEq]

theorem pt_norm : ‖pt‖ ≤ 1 := by
  unfold pt
  refine (norm_add_le _ _).trans ?_
  rw [PiLp.norm_single, PiLp.norm_single]; norm_num

theorem cross_seven (p : Fin 9 × Fin 3) : cross 7 pt p = 0 := by
  obtain ⟨j, c⟩ := p
  rw [cross_apply, pt_apply 7, pt_apply 7]
  simp

theorem cross_eight (j : Fin 9) (c : Fin 3) : cross 8 pt (j, c) = 1 / 4 * (1 * (if j = 0 then 1 else 0) * if c = 2 then 1 else 0) := by
  simp only [cross_apply, pt_apply]
  fin_cases j <;> fin_cases c <;> simp
  norm_num

theorem L_valley : L (FCP.FrameField.valley 1 (fun j => if j = 0 then 1 else 0) fun c => if c = 2 then 1 else 0) ≠ 0 := by
  rw [L_Z, ← norm_pos_iff, FCP.Transport.same_anchor _ _ (by simp) (by simp) X, norm_pos_iff]
  refine FCP.Channel.channel X ?_
  rw [eval_X]; unfold FCP.Channel.e₀
  exact neg_ne_zero.mpr (by positivity)

theorem L_eight : L (cross 8 pt) ≠ 0 := by
  have h : cross 8 pt = (1 / 4 : ℝ) • FCP.FrameField.valley 1 (fun j => if j = 0 then 1 else 0) (fun c => if c = 2 then 1 else 0) := by
    ext ⟨j, c⟩; exact cross_eight j c
  rw [h, L_smul]; exact smul_ne_zero (by norm_num) L_valley

theorem L_seven : L (cross 7 pt) = 0 := by
  have h : cross 7 pt = (0 : ℝ) • cross 7 pt := by ext p; rw [zero_smul, cross_seven]; rfl
  rw [h, L_smul, zero_smul]

theorem v_pt (k : Fin 9) : v k pt = L (cross k pt) := by
  rw [v_apply, radialCutoff_one (by rw [one_mul]; exact pow_le_one₀ (norm_nonneg _) pt_norm), Complex.ofReal_one, one_smul]

theorem top_apply {N : ℕ} (w : Fin 9 → SmoothCore N) (x : Boson N) : top w x = w 8 x + Complex.I • w 7 x := rfl

theorem top_ne : top v ≠ 0 := fun h => L_eight (by
  have h1 := top_apply v pt
  rw [v_pt, v_pt, L_seven, smul_zero, add_zero, h] at h1
  exact h1.symm)

theorem top_odd : top v ∈ oddPhysical :=
  ⟨(odd_iff _).mpr (top_space coreToL2_injective rot_symmetric FCP.OddTurn.v_isVec), Submodule.add_mem _ (v_invariant 8) (Submodule.smul_mem _ _ (v_invariant 7))⟩

/-- **Nonzero gauge-invariant core functions of odd type exist.** -/
theorem odd_ne_bot : oddPhysical ≠ ⊥ := fun h => top_ne (by have h1 := top_odd; rwa [h, Submodule.mem_bot] at h1)

/-! ### Infinitely many. -/

/-- A finite-dimensional space of functions stable under a multiplication on which no nonzero function is an eigenvector is zero. -/
theorem infinite_of_free {V : Type*} [AddCommGroup V] [Module ℂ V] (D : Submodule ℂ V) (T : Module.End ℂ V) (hD : D ≠ ⊥) (hT : ∀ f ∈ D, T f ∈ D) (h : ∀ (c : ℂ) (f : V), T f = c • f → f = 0) : ¬ FiniteDimensional ℂ D := fun hf => by
  have := (Submodule.nontrivial_iff_ne_bot).mpr hD
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict hT)
  obtain ⟨f, hf⟩ := hc.exists_hasEigenvector
  refine hf.2 (Subtype.ext (h c f ?_))
  exact congrArg Subtype.val hf.apply_eq_smul

/-- A continuous function supported on a level set of `1 + ‖x‖²` vanishes. -/
theorem sphere_zero {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] {f : E → F} (hf : Continuous f) (r : ℝ) (h : ∀ x, ‖x‖ ≠ r → f x = 0) (hE : Nontrivial E) (x : E) : f x = 0 := by
  classical
  by_contra h0
  have hx : ‖x‖ = r := by_contra fun hn => h0 (h x hn)
  obtain ⟨y, hy⟩ : ∃ y : E, y ≠ 0 := exists_ne 0
  let w : E := if x = 0 then y else x
  have hw : w ≠ 0 := by unfold w; split_ifs with h1; exacts [hy, h1]
  have hc : Filter.Tendsto (fun t : ℝ => f (x + t • w)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by
    have h1 : Continuous fun t : ℝ => f (x + t • w) := by fun_prop
    have h2 := h1.tendsto 0
    rw [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine h0 (tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine (h _ fun hn => ?_).symm
  have ht0 : 0 < t := ht
  by_cases h1 : x = 0
  · have : ‖t • w‖ = 0 := by rw [h1, zero_add] at hn; rw [hn, ← hx, h1, norm_zero]
    exact hw ((smul_eq_zero.mp (norm_eq_zero.mp this)).resolve_left ht0.ne')
  · have e : x + t • w = (1 + t) • x := by unfold w; rw [ite_eq_right h1, add_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← hx] at hn
    have : 0 < ‖x‖ := norm_pos_iff.mpr h1
    nlinarith

theorem weight_free {N : ℕ} (hN : Nontrivial (Boson N)) {b : Boson N → ℝ} (hb : ∀ x y : Boson N, b x = b y → ‖x‖ = ‖y‖) (c : ℂ) (f : SmoothCore N) (h : ∀ x, (b x : ℂ) • f x = c • f x) : f = 0 := DFunLike.ext _ _ fun x => by
  change f x = 0
  by_contra h0
  refine h0 (sphere_zero f.continuous ‖x‖ (fun y hy => ?_) hN x)
  by_contra hy0
  have e : ∀ z, f z ≠ 0 → (b z : ℂ) = c := fun z hz => by
    have h1 : ((b z : ℂ) - c) • f z = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hz)
  exact hy (hb y x (Complex.ofReal_injective ((e y hy0).trans (e x h0).symm)))

theorem bracket_inj (x y : Boson 2) (h : FCP.HeavySpace.bracket x = FCP.HeavySpace.bracket y) : ‖x‖ = ‖y‖ := by
  unfold FCP.HeavySpace.bracket at h
  have h1 := (Real.sqrt_inj (by positivity) (by positivity)).mp h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (add_left_cancel h1)

theorem cutoff_apply {N : ℕ} (χ : Boson N → ℝ) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (f : SmoothCore N) (x : Boson N) : realCutoff χ hχ f x = (χ x : ℂ) • f x := rfl

theorem exists_mult (D : AlgebraData 2) : ∃ T : Module.End ℂ (SmoothCore 2), (∀ f x, T f x = (FCP.HeavySpace.bracket x : ℂ) • f x) ∧ ∀ c d f, T (rot D c d f) = rot D c d (T f) := by
  have h1 := cutoff_apply FCP.HeavySpace.bracket FCP.HeavySpace.bracket_smooth
  have h3 := rot_cutoff D FCP.HeavySpace.bracket FCP.HeavySpace.bracket_smooth FCP.HeavySpace.bracket_angular
  obtain ⟨T, hT⟩ : ∃ T : Module.End ℂ (SmoothCore 2), ∀ f, realCutoff FCP.HeavySpace.bracket FCP.HeavySpace.bracket_smooth f = T f := ⟨realCutoff FCP.HeavySpace.bracket FCP.HeavySpace.bracket_smooth, fun _ => rfl⟩
  refine ⟨T, fun f x => ?_, fun c d f => ?_⟩
  · rw [← hT]; exact h1 f x
  · rw [← hT, ← hT]; exact (h3 c d f).symm

theorem mult_invariant {T : SmoothCore 2 → SmoothCore 2} (hT : ∀ f x, T f x = (FCP.HeavySpace.bracket x : ℂ) • f x) {f : SmoothCore 2} (hf : f ∈ (G).invariantCore) : T f ∈ (G).invariantCore :=
  FCP.Approximation.mem_invariantCore _ fun g x => by
    have h1 : FCP.HeavySpace.bracket ((G).boson g x) = FCP.HeavySpace.bracket x := by unfold FCP.HeavySpace.bracket; rw [LinearIsometryEquiv.norm_map]
    rw [hT, hT, map_smul, h1]
    exact congrArg _ ((G).invariantCore_equivariant ⟨f, hf⟩ g x)

theorem boson_nontrivial : Nontrivial (Boson 2) := ⟨pt, 0, fun h => L_eight (by
  have h1 : cross 8 pt = (0 : ℝ) • cross 8 pt := by
    ext ⟨j, c⟩
    have h2 : ∀ p, pt p = 0 := fun p => congrArg (fun z : Boson 2 => z p) h
    rw [zero_smul, cross_apply, h2 (8, c + 1), h2 (8, c + 2), zero_mul, zero_mul, sub_zero]; rfl
  rw [h1, L_smul, zero_smul])⟩

/-- **The space is infinite-dimensional.** -/
theorem odd_infinite : ¬ FiniteDimensional ℂ oddPhysical := by
  obtain ⟨T, h1, h2⟩ := exists_mult M
  refine infinite_of_free oddPhysical T odd_ne_bot (fun f hf => ⟨odd_map T h2 hf.1, mult_invariant h1 hf.2⟩) fun c f h => ?_
  exact weight_free boson_nontrivial bracket_inj c f fun x => (h1 f x).symm.trans (congrArg (fun g : SmoothCore 2 => g x) h)

/-- **Discrete, positive, infinite spectrum of the original Hamiltonian on odd types.** -/
theorem odd_levels : ∃ E : ℝ → Submodule ℂ (FullL2 2), (∀ l u, u ∈ E l ↔ IsEigen l u ∧ u ∈ (oddPhysical.map coreToL2).topologicalClosure) ∧
    (⨆ l, E l).topologicalClosure = (oddPhysical.map coreToL2).topologicalClosure ∧ (∀ l, FiniteDimensional ℂ (E l)) ∧ {l | E l ≠ ⊥}.Infinite ∧ (∀ L : ℝ, {l | l ≤ L ∧ E l ≠ ⊥}.Finite) ∧
    ∃ l₀ : ℝ, 0 < l₀ ∧ E l₀ ≠ ⊥ ∧ ∀ l, E l ≠ ⊥ → l₀ ≤ l := by
  have hc := FCP.OddSpectrum.compact
  obtain ⟨ε, hε, h4⟩ := FCP.OddSpectrum.odd_positive
  have h5 := FCP.PhysicalSpectrum.eig_infinite coreToL2_injective hc odd_infinite
  refine ⟨eig (coreToL2 (N := 2)) charges oddPhysical, fun l u => ?_, eig_complete hc, eig_finite hc, h5, eig_discrete hc, ?_⟩
  · rw [eig_eq hc FCP.OddSpectrum.odd_eig_le l]
    exact and_congr_left fun _ => eig_iff_hamiltonian M G l u
  · obtain ⟨L₀, hL⟩ := h5.nonempty
    obtain ⟨l₀, ⟨hl1, hl2⟩, hmin⟩ := Set.exists_min_image _ id (eig_discrete hc L₀) ⟨L₀, le_refl L₀, hL⟩
    refine ⟨l₀, lt_of_lt_of_le hε (eig_ge h4 hl2), hl2, fun l hl => ?_⟩
    by_cases h8 : l ≤ L₀
    · exact hmin l ⟨h8, hl⟩
    · exact hl1.trans (not_le.mp h8).le

#print axioms odd_ne_bot
#print axioms odd_infinite
#print axioms odd_levels
end
end FCP.OddNonzero
