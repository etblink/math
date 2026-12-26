import InvariantSpectrum

/-! LOCAL CANDIDATE, not qualified. Obligation W2: the trial functions of RIS1 as far out as wanted.

`trial_ratio_far` is `Trial.trial_ratio` with one more conclusion, `L₀ ≤ L`; the proof is copied from there and changed in three places. `far` states it for the original model together with the support and the invariance. -/
set_option autoImplicit false

namespace FCP.FarTrial
noncomputable section

section Copy
open Trial LineCalc PotentialCalc PhaseCalc FilterCalc FieldBound PairLevels PointEstimate Exponent ShellMass Finset Polynomial MeasureTheory
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Fin 3 → Fin 9 → E →L[ℂ] E} {f : B → E →L[ℝ] E} {s : E} {z b q : ℝ}

set_option maxHeartbeats 800000 in
/-- `Trial.trial_ratio` with `L₀ ≤ L`. -/
theorem trial_ratio_far (h : Data K f s z b q) (k L₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ L : ℝ, L₀ ≤ L ∧ 0 < L ∧ 0 < ∫ x, ‖Φ f s k L x‖ ^ 2 ∧ ∫ x, ‖H f (Φ f s k L) x - (k ^ 2 / 2) • Φ f s k L x‖ ^ 2 ≤ δ * ∫ x, ‖Φ f s k L x‖ ^ 2 := by
  obtain ⟨a₁, a₂, -, -, ha⟩ := Cutoff.χ_bounds
  set q₀ := Q a₁ a₂ k (size ‖s‖) q with hq₀
  have hz := h.hz
  have hN : 0 < N₀ := by unfold N₀; positivity
  have hR : 0 < R₀ := by unfold R₀; positivity
  -- how large `2^J` must be
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (8 * b ^ 2 * N₀ * R₀ / z ^ 2 + 4 * q₀ ^ 2 * N₀ * (R₀ + 1) / (z ^ 2 * δ) + 2 + |L₀|) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨j, hj, hg⟩ := good_shell J
  let L : ℝ := 2 ^ (j + 3)
  have hLJ : (2 : ℝ) ^ J ≤ L := pow_le_pow_right₀ (by norm_num) (by omega)
  have p1 : 0 ≤ 8 * b ^ 2 * N₀ * R₀ / z ^ 2 := by positivity
  have p2 : 0 ≤ 4 * q₀ ^ 2 * N₀ * (R₀ + 1) / (z ^ 2 * δ) := by positivity
  have hL₀ : 0 ≤ |L₀| := abs_nonneg _
  have hL2 : 2 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLa : 8 * b ^ 2 * N₀ * R₀ ≤ L * z ^ 2 := by
    rw [← div_le_iff₀ (by positivity)]; linarith
  have hLb : 4 * q₀ ^ 2 * N₀ * (R₀ + 1) ≤ L * (z ^ 2 * δ) := by
    rw [← div_le_iff₀ (by positivity)]; linarith
  have e1 : L / 2 = 2 ^ (j + 2) := by change (2 : ℝ) ^ (j + 3) / 2 = _; rw [pow_succ]; ring
  have e2 : 4 * L = 2 ^ (j + 5) := by change 4 * (2 : ℝ) ^ (j + 3) = _; rw [pow_add 2 j 5, pow_add 2 j 3]; ring
  have hm := mass_pos (j + 2)
  have cΦ := (Φ_smooth h.smooth s k hL0).continuous
  have iΦ : Integrable fun x => ‖Φ f s k L x‖ ^ 2 := sq_integrable cΦ (R := 4 * L) fun x hx => Φ_high f s k hL0 hx.le
  have iΨ : Integrable fun x => ‖H f (Φ f s k L) x - (k ^ 2 / 2) • Φ f s k L x‖ ^ 2 :=
    sq_integrable ((H_continuous h k hL0).sub (cΦ.const_smul _)) (R := 4 * L) fun x hx => by
      obtain ⟨a, b⟩ := H_zero f s k hL0 (Or.inr hx); rw [a, b, smul_zero, sub_zero]
  -- lower bound of the norm
  have low := lower (Φ := Φ f s k L) (a := z ^ 2 / 2) (b := 2 * b ^ 2 / L) (by positivity) hg iΦ fun x hx => by
    have hx1 : L ≤ ‖x‖ := hx.1
    have hx2 : ‖x‖ < 2 * L := by have := hx.2; rw [pow_succ] at this; linarith
    have hr : 0 < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := norm_pos_iff.mp hr
    have hG := G_nonneg x
    have hc : ‖Cutoff.c k L ‖x‖‖ = 1 := by
      rw [Cutoff.c_norm]; exact Cutoff.χ_one (by rw [le_div_iff₀ hL0]; linarith) (by rw [div_le_iff₀ hL0]; linarith)
    have hn : ‖Φ f s k L x‖ ^ 2 = Real.exp (-(2 * G x)) * ‖Zv f s x‖ ^ 2 := by
      unfold Φ F u
      rw [norm_smul, norm_smul, hc, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hn]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hgap : (Real.sqrt (V x) / ‖x‖ ^ 2) ^ 2 ≤ 2 * G x / L := by
      rw [div_pow, Real.sq_sqrt (V_nonneg' x), V_G hx0, div_le_div_iff₀ (by positivity) hL0]
      have t1 : L ≤ ‖x‖ ^ 3 := by nlinarith [sq_nonneg ‖x‖, one_le_pow₀ (n := 2) (by linarith : (1 : ℝ) ≤ ‖x‖)]
      have t2 : 2 * μ ≤ 2 := by linarith [μ_le]
      calc 2 * μ * (G x * ‖x‖) * L ≤ 2 * (G x * ‖x‖) * ‖x‖ ^ 3 := by gcongr
        _ = _ := by ring
    have hZ := h.low x hx0
    have hy : 0 ≤ b * (Real.sqrt (V x) / ‖x‖ ^ 2) := mul_nonneg h.hb (by positivity)
    have t3 : z ^ 2 / 2 - (b * (Real.sqrt (V x) / ‖x‖ ^ 2)) ^ 2 ≤ ‖Zv f s x‖ ^ 2 := by
      set y := b * (Real.sqrt (V x) / ‖x‖ ^ 2)
      by_cases hzy : y ≤ z
      · have : (z - y) ^ 2 ≤ ‖Zv f s x‖ ^ 2 := pow_le_pow_left₀ (by linarith) hZ 2
        nlinarith [sq_nonneg (z - 2 * y)]
      · nlinarith [sq_nonneg ‖Zv f s x‖, not_le.mp hzy]
    refine le_trans ?_ t3
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hgap (sq_nonneg b)
    have e : 2 * b ^ 2 / L * G x = b ^ 2 * (2 * G x / L) := by ring
    linarith
  -- upper bound of the defect
  have up := upper (Ψ := fun x => H f (Φ f s k L) x - (k ^ 2 / 2) • Φ f s k L x) (D := q₀ ^ 2 / L) (by positivity) hg iΨ (fun x hx => by
      constructor
      · by_contra hc
        obtain ⟨a, b⟩ := H_zero f s k hL0 (Or.inl (by rw [e1]; exact not_le.mp hc)); exact hx (by simp only [a, b, smul_zero, sub_zero])
      · by_contra hc
        rcases eq_or_lt_of_le (not_lt.mp hc) with hc | hc
        · -- on the sphere itself, by continuity
          refine hx ?_
          have hcont : Continuous fun x => H f (Φ f s k L) x - (k ^ 2 / 2) • Φ f s k L x := (H_continuous h k hL0).sub (cΦ.const_smul _)
          have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [← hc]; positivity)
          have hl : Filter.Tendsto (fun t : ℝ => (1 + t) • x) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
            have : Continuous fun t : ℝ => (1 + t) • x := by fun_prop
            simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
          refine tendsto_nhds_unique ((hcont.tendsto x).comp hl) (tendsto_const_nhds.congr' ?_)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : 0 < t := ht
          have : 4 * L < ‖(1 + t) • x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), e2, hc]; nlinarith [norm_pos_iff.mpr hx0]
          obtain ⟨a, b⟩ := H_zero f s k hL0 (Or.inr this)
          simp only [Function.comp, a, b, smul_zero, sub_zero]
        · obtain ⟨a, b⟩ := H_zero f s k hL0 (Or.inr (by rw [e2]; exact hc)); exact hx (by simp only [a, b, smul_zero, sub_zero])) fun x hx => by
    have h1 := H_bound h ha k hL2 (x := x) (by rw [e1]; exact hx)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans (le_of_eq ?_)
    have e3 : Real.exp (-(2 * G x)) = Real.exp (-G x) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e3, ← hq₀, mul_pow, mul_pow, div_pow, Real.sq_sqrt hL0.le]; ring
  -- comparison
  have hlow : z ^ 2 / 4 * mass (G : B → ℝ) (j + 3) ≤ ∫ x, ‖Φ f s k L x‖ ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hm.le) low
    have : 2 * b ^ 2 / L * N₀ * R₀ ≤ z ^ 2 / 4 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hL0]; linarith
    linarith
  refine ⟨L, (le_abs_self L₀).trans (by linarith), hL0, lt_of_lt_of_le (by positivity) hlow, up.trans ?_⟩
  have h5 : q₀ ^ 2 / L * N₀ * (R₀ + 1) ≤ δ * (z ^ 2 / 4) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hL0]; linarith
  calc q₀ ^ 2 / L * N₀ * (R₀ + 1) * mass (G : B → ℝ) (j + 3) ≤ δ * (z ^ 2 / 4) * mass (G : B → ℝ) (j + 3) := mul_le_mul_of_nonneg_right h5 hm.le
    _ = δ * (z ^ 2 / 4 * mass (G : B → ℝ) (j + 3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hδ.le
end Copy

open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData MeasureTheory
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "avg" => pairedRotationHaarProjection

/-- `trial_ratio_far` with a complex scalar. -/
theorem ratio_complex {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {K : Fin 3 → Fin 9 → W →L[ℂ] W} {φ : Boson 2 → W →L[ℝ] W} {s : W} {z b q : ℝ} (h : Trial.Data K φ s z b q) (k L₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, L₀ ≤ L ∧ 0 < L ∧ ∀ ψ : Boson 2 → W, ψ = Trial.Φ φ s k L → 0 < ∫ x, ‖ψ x‖ ^ 2 ∧ (∀ x, ‖x‖ < L / 2 ∨ 4 * L < ‖x‖ → ψ x = 0) ∧
      ∀ χ : Boson 2 → W, (∀ x, χ x = Trial.H φ ψ x) → ∫ x, ‖χ x - ((k ^ 2 / 2 : ℝ) : ℂ) • ψ x‖ ^ 2 ≤ δ * ∫ x, ‖ψ x‖ ^ 2 := by
  obtain ⟨L, h0, h1, h2, h3⟩ := trial_ratio_far h k L₀ hδ
  refine ⟨L, h0, h1, fun ψ hψ => ?_⟩
  subst hψ
  refine ⟨h2, fun x hx => (Trial.H_zero φ s k h1 hx).2, fun χ hχ => ?_⟩
  simp only [Complex.coe_smul, hχ]
  exact h3

/-- **Trial functions far out.** Gauge invariant, fixed by the rotation average, supported in `L/2 ≤ |x| ≤ 4L` with `L ≥ L₀`, almost eigenvectors. -/
theorem far (α : SpinIndex) (k L₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ L : ℝ, L₀ ≤ L ∧ 0 < L ∧ ∃ f ∈ (G).invariantCore, avg (coreToL2 f) = coreToL2 f ∧ 0 < ‖coreToL2 f‖ ∧ (∀ x : Boson 2, ‖x‖ < L / 2 ∨ 4 * L < ‖x‖ → f x = 0) ∧
    ‖coreToL2 ((M).charge α ((M).charge α f)) - ((k ^ 2 / 2 : ℝ) : ℂ) • coreToL2 f‖ ^ 2 ≤ δ * ‖coreToL2 f‖ ^ 2 := by
  obtain ⟨L, hL0, hL, hr⟩ := ratio_complex Invariance.original_data k L₀ hδ
  obtain ⟨f, hf⟩ := FullSpectrum.evalN_make (N := 2) (Invariance.Ψ k L) (Trial.Φ_smooth Invariance.original_data.smooth _ k hL) (Trial.Φ_support _ _ k hL)
  have hfx : ∀ x, f x = Invariance.Ψ k L x := fun x => congrFun hf x
  have hinv : f ∈ (G).invariantCore := FCP.Approximation.mem_invariantCore f fun g x => by rw [hfx, hfx, Invariance.Ψ_gauge]
  obtain ⟨hp, hz, hr⟩ := hr (FullSpectrum.evalN 2 f) hf
  have h1 : ‖coreToL2 f‖ ^ 2 = ∫ x, ‖FullSpectrum.evalN 2 f x‖ ^ 2 := FullSpectrum.evalN_norm f
  refine ⟨L, hL0, hL, f, hinv, Invariance.average_core_of_planes fun i hi t x => by rw [hfx, hfx, Invariance.Ψ_plane k L i hi t x], InvariantSpectrum.pos_of_sq (norm_nonneg _) (h1 ▸ hp), hz, ?_⟩
  rw [h1, InvariantSpectrum.norm_of_values]
  exact hr (FullSpectrum.evalN 2 ((M).charge α ((M).charge α f))) (InvariantSpectrum.square_value α hinv)

#print axioms trial_ratio_far
#print axioms far
end
end FCP.FarTrial
