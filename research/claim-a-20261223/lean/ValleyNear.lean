import ValleyProfile
import ValleyEstimate

/-! LOCAL CANDIDATE, not qualified. The trial functions are approximate eigenvectors of one charge.

Stated for any space of test functions on `ℝ²⁷` whose charge is the finite sum `chargeAt`. -/
set_option autoImplicit false

namespace FCP.ValleyNear
noncomputable section
open Filter Topology MeasureTheory FCP.ValleyAlgebra FCP.ValleyTrial FCP.ValleyCharge FCP.ValleyVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {T : Type*} [AddCommGroup T] [Module ℂ T] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- What is used of the space of test functions and of the charge. `ev` is evaluation, `L` the map to the Hilbert space. -/
structure Setting (θ : Fin 16 → Fin 3 → (E →L[ℂ] E)) (vac : E) (α : Fin 16) (ev : T →ₗ[ℂ] (P → E)) (L : T →ₗ[ℂ] W) (Q : T → T) : Prop where
  car : CAR θ
  symm : ∀ b C x y, inner ℂ (θ b C x) y = inner ℂ x (θ b C y)
  kills : ∀ b C, minus θ b C vac = 0
  ne : vac ≠ 0
  make : ∀ F : P → E, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → ∃ f, ev f = F
  norm : ∀ f, ‖L f‖ ^ 2 = ∫ x, ‖ev f x‖ ^ 2
  integrable : ∀ f, Integrable fun x => ‖ev f x‖ ^ 2
  charge : ∀ f x, ev (Q f) x = chargeAt θ α (fun i C => fderiv ℝ (ev f) x (EuclideanSpace.single (i, C) 1)) (co x) (ev f x)

variable {θ : Fin 16 → Fin 3 → (E →L[ℂ] E)} {vac : E} {α : Fin 16} {ev : T →ₗ[ℂ] (P → E)} {L : T →ₗ[ℂ] W} {Q : T → T}

omit [CompleteSpace E] in
/-- Off the shell the trial function and its charge vanish. -/
theorem off_shell (α : Fin 16) {n k : ℝ} (hn : 0 < n) {Φ : (Fin 3 → ℝ) → E} (h1 : ∀ u, sz u ≤ 1 → Φ u = 0) (h2 : ∀ u, 64 ≤ sz u → Φ u = 0) (x : P) (hx : ¬ shell n x) :
    trial n k Φ x = 0 ∧ chargeAt θ α (fun i C => fderiv ℝ (trial n k Φ) x (EuclideanSpace.single (i, C) 1)) (co x) (trial n k Φ x) = 0 := by
  have e : (trial n k Φ) =ᶠ[𝓝 x] fun _ => (0 : E) := ((shell_closed n).isOpen_compl.eventually_mem hx).mono fun y hy => trial_zero hn h1 h2 hy
  have e0 : trial n k Φ x = 0 := trial_zero hn h1 h2 hx
  have e1 : fderiv ℝ (trial n k Φ) x = 0 := by rw [e.fderiv_eq (𝕜 := ℝ), fderiv_const_apply]
  exact ⟨e0, by rw [e0, e1]; simp [chargeAt]⟩

theorem weight_le {g : ℝ} (hg : 0 ≤ g) : ((1 + g) * Real.exp (-g)) ^ 2 ≤ 4 * Real.exp (-g) := by
  have h1 := Real.add_one_le_exp (g / 2)
  have h2 : (1 + g) ^ 2 ≤ (2 * Real.exp (g / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 : Real.exp (g / 2) ^ 2 = Real.exp g := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : Real.exp g * Real.exp (-g) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 := Real.exp_pos (-g)
  calc ((1 + g) * Real.exp (-g)) ^ 2 = (1 + g) ^ 2 * Real.exp (-g) * Real.exp (-g) := by ring
    _ ≤ (2 * Real.exp (g / 2)) ^ 2 * Real.exp (-g) * Real.exp (-g) := by gcongr
    _ = 4 * (Real.exp (g / 2) ^ 2) * Real.exp (-g) * Real.exp (-g) := by ring
    _ = 4 * (Real.exp g * Real.exp (-g)) * Real.exp (-g) := by rw [h3]; ring
    _ = 4 * Real.exp (-g) := by rw [h4, mul_one]

theorem cut_bound : ∃ C, ∀ t, |deriv cut t| ≤ C := by
  have h1 : Continuous (deriv cut) := (cut_contDiff (n := 1)).continuous_deriv (by norm_num)
  have h2 : ∀ t, t ∉ Set.Icc (0 : ℝ) 3 → deriv cut t = 0 := fun t ht => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have : cut =ᶠ[𝓝 t] fun _ => 1 := (eventually_lt_nhds ht).mono fun s hs => Real.smoothTransition.one_of_one_le (by linarith)
      rw [this.deriv_eq, deriv_const]
    · have : cut =ᶠ[𝓝 t] fun _ => 0 := (eventually_gt_nhds ht).mono fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [this.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support (HasCompactSupport.intro isCompact_Icc h2)
  exact ⟨C, fun t => by rw [← Real.norm_eq_abs]; exact hC t⟩

def sig (τ : Bool) : ℝ := if τ then 1 else -1
theorem sig_sq (τ : Bool) : sig τ * sig τ = 1 := by cases τ <;> norm_num [sig]

/-- A point where the trial functions are visible. -/
def spot (n : ℝ) : P := WithLp.toLp 2 fun p => if p = (1, 0) then n ^ 4 * 3 else 0

omit [CompleteSpace E] in
theorem trial_spot {n : ℝ} (hn : 0 < n) (k : ℝ) (Φ : (Fin 3 → ℝ) → E) : sz (val n (spot n)) = 9 ∧ ‖trial n k Φ (spot n)‖ = ‖Φ (val n (spot n))‖ := by
  have c1 : co (spot n) 1 = ![n ^ 4 * 3, 0, 0] := by funext A; fin_cases A <;> simp [co, spot]
  have c2 : ∀ i, i ≠ 1 → co (spot n) i = 0 := fun i hi => by funext A; simp [co, spot, hi]
  have hz : zz (spot n) = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun A _ => by
    by_cases hi : i = 1
    · exact ite_eq_left hi
    · rw [ite_eq_right hi, c2 i hi]; simp
  have hc : cc (spot n) = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun A _ => by
    by_cases hi : i = 1
    · rw [hi, c1]; fin_cases A <;> simp [cr]
    · rw [c2 i hi]; fin_cases A <;> simp [cr]
  have hv : val n (spot n) = ![3, 0, 0] := by
    funext A; unfold val; rw [c1]; fin_cases A
    · simp; field_simp
    · simp
    · simp
  refine ⟨by rw [hv]; simp [sz, Fin.sum_univ_three]; norm_num, ?_⟩
  unfold trial amp gg cut
  rw [hz, hc, zero_div, zero_div, sub_zero, Real.smoothTransition.one_of_one_le (by norm_num)]
  simp [norm_smul, Complex.norm_exp]

/-- **Approximate eigenvectors of one charge.** For each accuracy, one of the two signs works. -/
theorem near (hm : Setting θ vac α ev L Q) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : Bool, ∃ f : T, (∃ n k : ℝ, ev f = trial n k (prof θ vac (cl α) (sig τ))) ∧ L f ≠ 0 ∧ ‖L (Q f) - ((sig τ * κ : ℝ) : ℂ) • L f‖ ≤ δ * ‖L f‖ := by
  have hcar := hm.car
  have hsy := hm.symm
  have hsg0 : ∀ b, sg b * sg b = 1 := by decide
  have hsg : (sg α : ℝ) * sg α = 1 := by exact_mod_cast hsg0 α
  choose Bd hgood using fun τ => prof_good hcar hm.kills (cl α) (sig_sq τ)
  obtain ⟨C, hC⟩ := cut_bound
  set k : ℝ := Real.sqrt 2 * (sg α : ℝ) * κ with hk
  have hμ : ∀ τ, k * (sg α : ℝ) * sig τ / Real.sqrt 2 = sig τ * κ := fun τ => by
    have : Real.sqrt 2 ≠ 0 := by positivity
    rw [hk]; field_simp; linear_combination κ * sig τ * hsg
  let K : Bool → ℝ := fun τ => 10260 * Bd τ + 108 * C * Bd τ
  let c : ℝ := 4 * ‖vac‖ ^ 2
  have hc : 0 < c := by have := norm_pos_iff.mpr hm.ne; positivity
  have hdet : 0 ≤ detc := by unfold detc; positivity
  let S : ℝ := (∑ τ, 4 * K τ ^ 2) * c⁻¹ * detc
  have hS : 0 ≤ S := mul_nonneg (mul_nonneg (Finset.sum_nonneg fun τ _ => by positivity) (by positivity)) hdet
  let n : ℝ := 2 + S / δ ^ 2
  have hn : 2 ≤ n := le_add_of_nonneg_right (by positivity)
  have hn0 : 0 < n := by linarith
  have hSn : S / n ^ 2 ≤ δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : S / δ ^ 2 ≤ n ^ 2 := by
      have h2 : S / δ ^ 2 ≤ n := by change _ ≤ 2 + S / δ ^ 2; linarith
      nlinarith
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  let Φ : Bool → (Fin 3 → ℝ) → E := fun τ => prof θ vac (cl α) (sig τ)
  choose f hf using fun τ => hm.make (trial n k (Φ τ)) (trial_contDiff n k (hgood τ).smooth) (trial_compact hn0 (hgood τ).small (hgood τ).large)
  have hoff := fun τ x hx => off_shell (θ := θ) α (k := k) hn0 (hgood τ).small (hgood τ).large x hx
  let r : Bool → T := fun τ => Q (f τ) - ((sig τ * κ : ℝ) : ℂ) • f τ
  have hr : ∀ τ, L (Q (f τ)) - ((sig τ * κ : ℝ) : ℂ) • L (f τ) = L (r τ) := fun τ => by
    change _ = L (Q (f τ) - ((sig τ * κ : ℝ) : ℂ) • f τ); rw [map_sub, map_smul]
  have hrv : ∀ τ x, ev (r τ) x = chargeAt θ α (fun i C => fderiv ℝ (trial n k (Φ τ)) x (EuclideanSpace.single (i, C) 1)) (co x) (trial n k (Φ τ) x) - ((sig τ * κ : ℝ) : ℂ) • trial n k (Φ τ) x := fun τ x => by
    change ev (Q (f τ) - ((sig τ * κ : ℝ) : ℂ) • f τ) x = _
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hm.charge, hf]
  have hr0 : ∀ τ x, ¬ shell n x → ev (r τ) x = 0 := fun τ x hx => by rw [hrv, (hoff τ x hx).2, (hoff τ x hx).1, smul_zero, sub_zero]
  have hr1 : ∀ τ x, shell n x → ‖ev (r τ) x‖ ^ 2 ≤ 4 * K τ ^ 2 / n ^ 2 * Real.exp (-gg x) := fun τ x hx => by
    have h1 := trial_charge (k := k) (theta_le hcar hsy) α (hgood τ) hC hn hx
    rw [hμ] at h1
    have h2 : ‖ev (r τ) x‖ ≤ K τ * ((1 + gg x) * Real.exp (-gg x)) / n := by
      rw [hrv]; exact h1
    calc ‖ev (r τ) x‖ ^ 2 ≤ (K τ * ((1 + gg x) * Real.exp (-gg x)) / n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = K τ ^ 2 / n ^ 2 * ((1 + gg x) * Real.exp (-gg x)) ^ 2 := by rw [mul_div_right_comm, mul_pow, div_pow]
      _ ≤ K τ ^ 2 / n ^ 2 * (4 * Real.exp (-gg x)) := mul_le_mul_of_nonneg_left (weight_le (gg_nonneg x)) (by positivity)
      _ = _ := by ring
  have hcmp := integral_compare (k := k) (Φ := Φ) (f := fun x => ∑ τ, ‖ev (r τ) x‖ ^ 2) (D := (∑ τ, 4 * K τ ^ 2) / n ^ 2) hc
    (fun u h1 h2 => by simpa [Φ, sig] using prof_norms hcar hsy hm.kills (cl α) u h1 h2) (fun τ => (hgood τ).smooth) (fun τ => (hgood τ).small) (fun τ => (hgood τ).large) hn
    (by positivity) (fun x => by positivity) (fun x hx => by
      rw [Finset.sum_div, Finset.sum_mul]; exact Finset.sum_le_sum fun τ _ => hr1 τ x hx) (fun x hx => Finset.sum_eq_zero fun τ _ => by rw [hr0 τ x hx]; simp)
  rw [integral_finsetSum _ fun τ _ => hm.integrable (r τ)] at hcmp
  have e1 : ∀ τ, ∫ x, ‖ev (r τ) x‖ ^ 2 = ‖L (r τ)‖ ^ 2 := fun τ => (hm.norm (r τ)).symm
  have e2 : ∀ τ, ∫ x, ‖trial n k (Φ τ) x‖ ^ 2 = ‖L (f τ)‖ ^ 2 := fun τ => by rw [hm.norm, hf]
  simp only [e1, e2] at hcmp
  have hcmp' : ∑ τ, ‖L (r τ)‖ ^ 2 ≤ δ ^ 2 * ∑ τ, ‖L (f τ)‖ ^ 2 := by
    refine hcmp.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun τ _ => by positivity))
    calc _ = S / n ^ 2 := by change _ = ((∑ τ, 4 * K τ ^ 2) * c⁻¹ * detc) / n ^ 2; ring
      _ ≤ _ := hSn
  -- one trial function is not zero
  have hne : ∃ τ, L (f τ) ≠ 0 := by
    have h9 := (trial_spot hn0 k (Φ true)).1
    have h1 := prof_norms hcar hsy hm.kills (cl α) (val n (spot n)) (by rw [h9]; norm_num) (by rw [h9]; norm_num)
    have h2 : ∃ τ, ev (f τ) (spot n) ≠ 0 := by
      by_contra h3
      push Not at h3
      have h4 : ∀ τ, ‖Φ τ (val n (spot n))‖ = 0 := fun τ => by
        rw [← (trial_spot hn0 k (Φ τ)).2]; rw [← hf]; exact norm_eq_zero.mpr (h3 τ)
      have h5 := h4 true
      have h6 := h4 false
      simp only [Φ, sig, ite_true, Bool.false_eq_true, ite_false] at h5 h6
      rw [h5, h6] at h1
      change c ≤ _ at h1; linarith
    obtain ⟨τ, h3⟩ := h2
    refine ⟨τ, fun h4 => h3 ?_⟩
    have h5 : ∫ x, ‖ev (f τ) x‖ ^ 2 = 0 := by rw [← hm.norm, h4]; simp
    have h6 : Continuous fun x => ‖ev (f τ) x‖ ^ 2 := by rw [hf]; exact (trial_contDiff n k (hgood τ).smooth).continuous.norm.pow 2
    have h7 := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) (hm.integrable (f τ))).mp h5
    have h8 := congrFun ((Continuous.ae_eq_iff_eq volume h6 continuous_const).mp h7) (spot n)
    exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h8)
  by_contra hno
  push Not at hno
  have h1 : ∀ τ, L (f τ) ≠ 0 → δ ^ 2 * ‖L (f τ)‖ ^ 2 < ‖L (r τ)‖ ^ 2 := fun τ h0 => by
    have h2 := hno τ (f τ) ⟨n, k, hf τ⟩ h0
    rw [hr] at h2
    rw [← mul_pow]; exact pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  have h2 : ∀ τ, δ ^ 2 * ‖L (f τ)‖ ^ 2 ≤ ‖L (r τ)‖ ^ 2 := fun τ => by
    by_cases h0 : L (f τ) = 0
    · rw [h0, norm_zero]; simp
    · exact (h1 τ h0).le
  obtain ⟨τ, h0⟩ := hne
  have h3 := Finset.sum_lt_sum (s := Finset.univ) (fun τ _ => h2 τ) ⟨τ, Finset.mem_univ τ, h1 τ h0⟩
  rw [← Finset.mul_sum] at h3
  linarith

/-- One sign works for every accuracy. -/
theorem near_all (hm : Setting θ vac α ev L Q) (κ : ℝ) :
    ∃ τ : Bool, ∀ δ > 0, ∃ f : T, (∃ n k : ℝ, ev f = trial n k (prof θ vac (cl α) (sig τ))) ∧ L f ≠ 0 ∧ ‖L (Q f) - ((sig τ * κ : ℝ) : ℂ) • L f‖ ≤ δ * ‖L f‖ := by
  by_contra h
  push Not at h
  obtain ⟨d1, p1, h1⟩ := h true
  obtain ⟨d2, p2, h2⟩ := h false
  obtain ⟨τ, f, a, b, c⟩ := near hm κ (lt_min p1 p2)
  cases τ
  · exact absurd (c.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))) (not_le.mpr (h2 f a b))
  · exact absurd (c.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))) (not_le.mpr (h1 f a b))

#print axioms near_all
end
end FCP.ValleyNear
