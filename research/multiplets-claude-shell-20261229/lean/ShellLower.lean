import ShellPenalty
import MixedCover
import Invariance
import FullSpectrum

/-! LOCAL CANDIDATE, not qualified. **The quantitative lower bound S2a for the original trial.**

`f = Ψ k L` is the invariant trial of RIS1 with `L = 2^(j+3)`, `j` a good shell. For every `m` there are `L₁` and an explicit `cS m > 0` such that for all good `L ≥ L₁` and **all** real `k`

  `‖Φ m zv wv f‖ ≥ cS m · L^(2m+4) · ‖f‖ > 0`.

The generic part is `ShellPenalty`. Here: the value of the trial, continuity of the angular function, the eight equal norms, and the constants. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.ShellLower
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.MixedAlgebra FCP.MixedType FCP.FrameField FCP.Transport FCP.AnchorLevels FCP.MixedTransport FCP.MixedCover FCP.Invariance FCP.ShellPenalty
open FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD33 Finset MeasureTheory
open ShellMass Exponent
local notation "M" => pairedAlgebraData
local notation "GG" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "g" => PhaseCalc.G

/-! ### The trial at a point. -/

theorem Ψ_value (k L : ℝ) (x : Boson 2) : Ψ k L x = PhaseCalc.u (Cutoff.c k L) x • Zp (‖x‖⁻¹ • x) := by
  have h := original_data.unit x
  change PhaseCalc.u (Cutoff.c k L) x • Trial.Zv FieldPowers.Y _ x = _
  rw [h]; rfl

theorem u_norm (k L : ℝ) (x : Boson 2) : ‖PhaseCalc.u (Cutoff.c k L) x‖ ^ 2 = Real.exp (-(2 * g x)) * Cutoff.χ (‖x‖ / L) ^ 2 := by
  unfold PhaseCalc.u
  rw [norm_smul, Cutoff.c_norm, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- The trial as a core function. -/
theorem exists_core (k : ℝ) {L : ℝ} (hL : 0 < L) : ∃ f : SmoothCore 2, ∀ x, f x = Ψ k L x := by
  obtain ⟨f, hf⟩ := FullSpectrum.evalN_make (N := 2) (Ψ k L) (Trial.Φ_smooth original_data.smooth _ k hL) (Trial.Φ_support _ _ k hL)
  exact ⟨f, fun x => congrFun hf x⟩

/-- Homogeneity, with the direction as a variable. -/
theorem scaled_sq (m : ℕ) (z w : Fin 9 → ℂ) {x u : Boson 2} {r : ℝ} (hx : x = r • u) (c : ℂ) (v : Fermion 2) : ‖Φx M m z w x (c • v)‖ ^ 2 = ‖c‖ ^ 2 * r ^ (2 * (2 * m + 4)) * ‖Φx M m z w u v‖ ^ 2 := by
  rw [hx, multiplier_scale, map_smul, norm_smul, norm_smul, mul_pow, mul_pow, norm_pow, Complex.norm_real, ← pow_mul, mul_comm (2 * m + 4) 2, pow_mul, Real.norm_eq_abs, sq_abs, ← pow_mul]
  ring

/-- The value of the multiplier on the trial, with the unit vector `u = x/‖x‖` as a variable. -/
theorem value_at (m : ℕ) (z w : Fin 9 → ℂ) (k L : ℝ) {f : SmoothCore 2} (hf : ∀ x, f x = Ψ k L x) {x u : Boson 2} (hx : x = ‖x‖ • u) (hu : ‖x‖⁻¹ • x = u) :
    ‖Φ M m z w f x‖ ^ 2 = Real.exp (-(2 * g x)) * Cutoff.χ (‖x‖ / L) ^ 2 * ‖x‖ ^ (2 * (2 * m + 4)) * ‖Φx M m z w u (Zp u)‖ ^ 2 := by
  rw [Φ_apply, hf, Ψ_value, hu, scaled_sq m z w hx, u_norm]

theorem polar {x : Boson 2} (hx : x ≠ 0) : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

/-! ### The angular function, and its continuity from the smoothness of one core function. -/

/-- The sum of the eight squared norms at a unit vector. -/
def Fs (m : ℕ) (u : Boson 2) : ℝ := ∑ i ∈ univ.erase (7 : Fin 9), ‖Φx M m (pol i zv) (pol i wv) u (Zp u)‖ ^ 2

theorem Fs_nonneg (m : ℕ) (u : Boson 2) : 0 ≤ Fs m u := sum_nonneg fun _ _ => sq_nonneg _

theorem exp_cancel (t : ℝ) : Real.exp (2 * t) * Real.exp (-(2 * t)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem gauge_continuous : ContinuousOn (fun u : Boson 2 => Real.exp (2 * g u)) (Metric.sphere 0 1) :=
  Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (G_continuousOn.mono fun u hu h => by
    rw [Set.mem_singleton_iff.mp h] at hu; simp at hu))

theorem undo {A X t c r : ℝ} {n : ℕ} (hc : c = 1) (hr : r = 1) (h : A = Real.exp (-(2 * t)) * c ^ 2 * r ^ n * X) : X = Real.exp (2 * t) * A := by
  rw [h, hc, hr, one_pow, one_pow, mul_one, mul_one, ← mul_assoc, exp_cancel, one_mul]

/-- On the unit sphere `Ψ 0 1` is `e^{-G} Zp`, up to a phase. -/
theorem sphere_sq (m : ℕ) (z w : Fin 9 → ℂ) {f : SmoothCore 2} (hf : ∀ x, f x = Ψ 0 1 x) {u : Boson 2} (hu : ‖u‖ = 1) : ‖Φx M m z w u (Zp u)‖ ^ 2 = Real.exp (2 * g u) * ‖Φ M m z w f u‖ ^ 2 :=
  undo (Cutoff.χ_one (by rw [hu, div_one]) (by rw [hu]; norm_num)) hu (value_at m z w 0 1 hf (by rw [hu, one_smul]) (by rw [hu, inv_one, one_smul]))

theorem Fs_continuous (m : ℕ) : ContinuousOn (Fs m) (Metric.sphere 0 1) := by
  obtain ⟨f, hf⟩ := exists_core 0 one_pos
  have h : ContinuousOn (fun u : Boson 2 => ∑ i ∈ univ.erase (7 : Fin 9), Real.exp (2 * g u) * ‖Φ M m (pol i zv) (pol i wv) f u‖ ^ 2) (Metric.sphere 0 1) :=
    continuousOn_finsetSum _ fun i _ => gauge_continuous.mul ((Φ M m (pol i zv) (pol i wv) f).continuous.norm.pow 2).continuousOn
  exact h.congr fun u hu => sum_congr rfl fun i _ => sphere_sq m _ _ hf (mem_sphere_zero_iff_norm.mp hu)

theorem Zp_continuous : ContinuousOn (fun u : Boson 2 => ‖Zp u‖ ^ 2) (Metric.sphere 0 1) := by
  obtain ⟨f, hf⟩ := exists_core 0 one_pos
  refine (gauge_continuous.mul (f.continuous.norm.pow 2).continuousOn).congr fun u hu => ?_
  have hu' := mem_sphere_zero_iff_norm.mp hu
  change ‖Zp u‖ ^ 2 = Real.exp (2 * g u) * ‖f u‖ ^ 2
  rw [hf, Ψ_value, norm_smul, mul_pow, u_norm, hu', inv_one, one_smul, div_one, Cutoff.χ_one le_rfl (by norm_num), one_pow, mul_one, ← mul_assoc, exp_cancel, one_mul]

/-- `D = max_{‖u‖=1} ‖Zp u‖²`. -/
def D₀ : ℝ := sSup ((fun u : Boson 2 => ‖Zp u‖ ^ 2) '' Metric.sphere 0 1)

theorem le_D₀ {u : Boson 2} (hu : ‖u‖ = 1) : ‖Zp u‖ ^ 2 ≤ D₀ :=
  le_csSup ((isCompact_sphere (0 : Boson 2) 1).bddAbove_image Zp_continuous) ⟨u, mem_sphere_zero_iff_norm.mpr hu, rfl⟩

theorem D₀_pos : 0 < D₀ := by
  have h1 : ∑ i : Fin 9, (axis 8 i) ^ 2 = 1 := by simp [axis]
  have h2 : ∑ b : Fin 3, (if b = 0 then (1 : ℝ) else 0) ^ 2 = 1 := by simp
  have h := le_D₀ (RankOne.valley_norm _ _ h1 h2)
  rw [(rank_one_point _ _ h1 h2).1] at h
  exact lt_of_lt_of_le (pow_pos z₀_pos 2) h

/-! ### The trial on a good shell. -/

theorem trial_plane (k L : ℝ) {f : SmoothCore 2} (hf : ∀ x, f x = Ψ k L x) (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) : pairedPlaneCoreAction i t f = f := by
  refine DFunLike.ext _ _ fun x => ?_
  rw [pairedPlaneCoreAction_apply, hf, hf]
  exact Ψ_plane k L i hi t x

/-- The eight integrated norms are equal. -/
theorem eight_equal (m : ℕ) (k L : ℝ) {f : SmoothCore 2} (hf : ∀ x, f x = Ψ k L x) (i : Fin 9) : ∫ x, ‖Φ M m (pol i zv) (pol i wv) f x‖ ^ 2 = ‖coreToL2 (Φ M m zv wv f)‖ ^ 2 := by
  rw [← coreToL2_norm_sq]
  unfold pol
  by_cases hi : i = 8
  · rw [ite_eq_left hi, ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_right hi, quarter_norm m zv wv i hi (trial_plane k L hf i hi)]

theorem upper_trial (k : ℝ) {j : ℕ} (hg : Good j) {f : SmoothCore 2} (hf : ∀ x, f x = Ψ k (2 ^ (j + 3)) x) : ‖coreToL2 f‖ ^ 2 ≤ D₀ * N₀ * (R₀ + 1) * mass (PhaseCalc.G) (j + 3) := by
  have hL : (0 : ℝ) < 2 ^ (j + 3) := by positivity
  rw [coreToL2_norm_sq]
  refine upper (Ψ := fun x => f x) D₀_pos.le hg (coreNormSq_integrable f) (fun x hx => ?_) fun x hx => ?_
  · rw [hf] at hx
    constructor
    · by_contra h
      have e : (2 : ℝ) ^ (j + 3) = 2 ^ (j + 2) * 2 := pow_succ _ _
      have h' := (not_le.mp h).le
      exact hx (Trial.Φ_low _ _ k hL (by rw [e]; linarith))
    · by_contra h
      refine hx (Trial.Φ_high _ _ k hL (le_trans (le_of_eq ?_) (not_lt.mp h)))
      rw [pow_add 2 j 5, pow_add 2 j 3]; ring
  · have h0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hx)
    rw [hf, Ψ_value, norm_smul, mul_pow, u_norm]
    have h1 := le_D₀ (mem_sphere_zero_iff_norm.mp (unit_sphere h0))
    have h2 : Cutoff.χ (‖x‖ / 2 ^ (j + 3)) ^ 2 ≤ 1 := pow_le_one₀ (Cutoff.χ_nonneg _) (Cutoff.χ_le _)
    have h3 : 1 ≤ (1 + g x) ^ 4 := one_le_pow₀ (by linarith [PhaseCalc.G_nonneg x])
    have he := (Real.exp_pos (-(2 * g x))).le
    calc Real.exp (-(2 * g x)) * Cutoff.χ (‖x‖ / 2 ^ (j + 3)) ^ 2 * ‖Zp (‖x‖⁻¹ • x)‖ ^ 2 ≤ Real.exp (-(2 * g x)) * 1 * D₀ :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 he) h1 (sq_nonneg _) (mul_nonneg he zero_le_one)
      _ = D₀ * (1 * Real.exp (-(2 * g x))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 he) D₀_pos.le

/-- `z₀² / 8^(2m)`: the average of the eight squared norms at rank one is at least four times this. -/
def α (m : ℕ) : ℝ := z₀ ^ 2 / 8 ^ (2 * m)
theorem α_pos (m : ℕ) : 0 < α m := div_pos (pow_pos z₀_pos 2) (by positivity)

/-- **The constant.** -/
def cS (m : ℕ) : ℝ := Real.sqrt (α m / (D₀ * N₀ * (R₀ + 1)))

theorem C_pos : 0 < D₀ * N₀ * (R₀ + 1) := mul_pos (mul_pos D₀_pos N₀_pos) (by linarith [R₀_pos])
theorem cS_pos (m : ℕ) : 0 < cS m := Real.sqrt_pos.mpr (div_pos (α_pos m) C_pos)

/-- On the middle shell the cutoff is one, and the eight squared norms add up to `r^(2k) e^{-2G} Fs`. -/
theorem shell_values (m : ℕ) (k : ℝ) {j : ℕ} {f : SmoothCore 2} (hf : ∀ x, f x = Ψ k (2 ^ (j + 3)) x) {x : Boson 2} (h1 : 2 ^ (j + 3) ≤ ‖x‖) (h2 : ‖x‖ < 2 ^ (j + 3 + 1)) :
    ‖x‖ ^ (2 * (2 * m + 4)) * Real.exp (-(2 * g x)) * Fs m (‖x‖⁻¹ • x) = ∑ i ∈ univ.erase (7 : Fin 9), ‖Φ M m (pol i zv) (pol i wv) f x‖ ^ 2 := by
  have hL : (0 : ℝ) < 2 ^ (j + 3) := by positivity
  have h0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hL h1)
  have hχ : Cutoff.χ (‖x‖ / 2 ^ (j + 3)) = 1 := Cutoff.χ_one (by rw [le_div_iff₀ hL, one_mul]; exact h1) (by
    have e : (2 : ℝ) ^ (j + 3 + 1) = 2 ^ (j + 3) * 2 := pow_succ _ _
    rw [div_le_iff₀ hL]; linarith)
  unfold Fs
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [value_at m _ _ k _ hf (polar h0) rfl, hχ]; ring

theorem eight_sum {I : Fin 9 → ℝ} {n : ℝ} (h : ∀ i, I i = n) : ∑ i ∈ univ.erase (7 : Fin 9), I i = 8 * n := by
  rw [sum_congr rfl fun i _ => h i, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem finish {q a mm n S : ℝ} {d : ℕ} (h : q ^ (2 * d) * (16 * a / 2) * mm ≤ S) (hS : S = 8 * n) : (q ^ d) ^ 2 * a * mm ≤ n := by
  rw [← pow_mul, mul_comm d 2]; linarith

theorem Fs_rank_one (m : ℕ) (n : Fin 9 → ℝ) (q : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1) (hq : ∑ b, q b ^ 2 = 1) : 2 * (16 * α m) ≤ Fs m (valley 1 n q) := by
  refine le_trans (le_of_eq ?_) (eight_lower hn hq m)
  unfold α; ring

/-- The lower bound by the mass of the shell. `L₁` depends on `m` only. -/
theorem lower_trial (m : ℕ) : ∃ L₁ : ℝ, ∀ j : ℕ, L₁ ≤ 2 ^ (j + 3) → Good j → ∀ (k : ℝ) (f : SmoothCore 2), (∀ x, f x = Ψ k (2 ^ (j + 3)) x) →
    (((2 : ℝ) ^ (j + 3)) ^ (2 * m + 4)) ^ 2 * α m * mass (PhaseCalc.G) (j + 3) ≤ ‖coreToL2 (Φ M m zv wv f)‖ ^ 2 := by
  have hα : 0 < 16 * α m := mul_pos (by norm_num) (α_pos m)
  obtain ⟨L₁, -, h⟩ := far_lower (F := Fs m) (a := 16 * α m) (T := 2 * N₀ * R₀) (Fs_continuous m) (fun u _ => Fs_nonneg m u) hα (mul_pos (mul_pos two_pos N₀_pos) R₀_pos) (Fs_rank_one m)
  exact ⟨L₁, fun j hj hg k f hf => finish (family_lower (univ.erase (7 : Fin 9)) (U := fun i => ⇑(Φ M m (pol i zv) (pol i wv) f)) (F := Fs m) (a := 16 * α m) hα (2 * m + 4) hg
    (fun i _ => coreNormSq_integrable (Φ M m (pol i zv) (pol i wv) f)) (fun u _ => Fs_nonneg m u) (fun x hx => (shell_values m k hf hx.1 hx.2).le) fun x hx => h x (hj.trans hx.1))
    (eight_sum fun i => eight_equal m k _ hf i)⟩

/-- **S2a.** On every good shell `L = 2^(j+3) ≥ L₁`, for every frequency `k`: the multiplier of degree `2m+4` keeps a fixed part of the norm. `L₁` and `cS m` do not depend on `k`. -/
theorem S2a (m : ℕ) : ∃ L₁ : ℝ, ∀ j : ℕ, L₁ ≤ 2 ^ (j + 3) → Good j → ∀ (k : ℝ) (f : SmoothCore 2), (∀ x, f x = Ψ k (2 ^ (j + 3)) x) →
    0 < ‖coreToL2 f‖ ∧ cS m * (2 ^ (j + 3)) ^ (2 * m + 4) * ‖coreToL2 f‖ ≤ ‖coreToL2 (Φ M m zv wv f)‖ := by
  obtain ⟨L₁, h⟩ := lower_trial m
  refine ⟨L₁, fun j hj hg k f hf => ⟨?_, ratio (norm_nonneg _) (α_pos m).le C_pos (h j hj hg k f hf) (upper_trial k hg hf)⟩⟩
  refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
  have h1 : f = 0 := by
    refine DFunLike.ext _ _ fun x => ?_
    have h2 : (0 : ℝ) = ∫ x, ‖f x‖ ^ 2 := by rw [← coreToL2_norm_sq, ← h0]; norm_num
    have h3 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x‖) (coreNormSq_integrable f)).mp h2.symm
    have h4 := (f.continuous.norm.pow 2).ae_eq_iff_eq volume continuous_const |>.mp h3
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (congrFun h4 x))
  have h5 := h j hj hg k f hf
  rw [h1, map_zero, map_zero, norm_zero] at h5
  have h6 : 0 < (((2 : ℝ) ^ (j + 3)) ^ (2 * m + 4)) ^ 2 * α m * mass (PhaseCalc.G) (j + 3) := mul_pos (mul_pos (by positivity) (α_pos m)) (mass_pos (j + 2))
  norm_num at h5
  linarith

/-- **The trials exist as far out as wanted**, gauge invariant, fixed by the rotation average, with an invariant nonzero image. -/
theorem exists_trial (m : ℕ) (k L₀ : ℝ) : ∃ (L : ℝ) (f : SmoothCore 2), L₀ ≤ L ∧ 0 < L ∧ (∀ x, f x = Ψ k L x) ∧ f ∈ (GG).invariantCore ∧ pairedRotationHaarProjection (coreToL2 f) = coreToL2 f ∧
    Φ M m zv wv f ∈ (GG).invariantCore ∧ 0 < ‖coreToL2 f‖ ∧ cS m * L ^ (2 * m + 4) * ‖coreToL2 f‖ ≤ ‖coreToL2 (Φ M m zv wv f)‖ ∧ 0 < ‖coreToL2 (Φ M m zv wv f)‖ := by
  obtain ⟨L₁, h⟩ := S2a m
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (max L₀ L₁) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨j, hj, hg⟩ := good_shell J
  have hL : (2 : ℝ) ^ J ≤ 2 ^ (j + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : (0 : ℝ) < 2 ^ (j + 3) := by positivity
  obtain ⟨f, hf⟩ := exists_core k hp
  obtain ⟨h1, h2⟩ := h j ((le_max_right _ _).trans (hJ.le.trans hL)) hg k f hf
  have hG : ∀ (a : GaugeGroup 2) x, f ((GG).boson a x) = (GG).fermion a (f x) := fun a x => by rw [hf, hf, Ψ_gauge]
  exact ⟨2 ^ (j + 3), f, (le_max_left _ _).trans (hJ.le.trans hL), hp, hf, FCP.Approximation.mem_invariantCore f hG,
    average_core_of_planes fun i hi t x => by rw [hf, hf, Ψ_plane k _ i hi t x],
    FCP.Approximation.mem_invariantCore _ (Φ_equivariant (GG) m zv wv hG), h1, h2, lt_of_lt_of_le (mul_pos (mul_pos (cS_pos m) (by positivity)) h1) h2⟩

#print axioms Fs_continuous
#print axioms lower_trial
#print axioms S2a
#print axioms exists_trial
end
end FCP.ShellLower
