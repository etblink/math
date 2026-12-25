import AnchorLevels
import FilterBound
import ColourNet

/-! LOCAL CANDIDATE, not qualified. Obligation S7, first part: explicit bounds without derivatives.

`‖Y x‖ ≤ 60 ‖x‖`. With the distance to rank one (`RankOne.rank_one`, in space and colour together): for every `x ≠ 0`
`‖Zp (x/‖x‖)‖ ≥ z₀ - cL √V/‖x‖²` and `‖(Y(x/‖x‖) - e₀) Zp‖ ≤ cP √V/‖x‖²`. -/
set_option autoImplicit false

namespace FCP.FieldBound
noncomputable section
open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.FieldPowers FCP.AnchorLevels FCP.BFSSMSYPythonGammaRows Polynomial
open PairLevels (μ μ_pos μ_sq)

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

section Generic
section Linear
variable {W : Type*} [AddCommGroup W] [Module ℝ W] {A : SpaceIndex × ColorIndex 2 → W} {f : Boson 2 → W} (hf : ∀ x, f x = ∑ p, x p • A p)
include hf
theorem lin_add (x y : Boson 2) : f (x + y) = f x + f y := by
  rw [hf, hf, hf, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => add_smul (x p) (y p) (A p)
theorem lin_smul (t : ℝ) (x : Boson 2) : f (t • x) = t • f x := by
  rw [hf, hf, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => mul_smul t (x p) (A p)
theorem lin_sub (x y : Boson 2) : f (x - y) = f x - f y := by
  have h := lin_add hf (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm
end Linear

/-- The double sum behind `coreY`. -/
theorem double_sum {V : Type*} [AddCommGroup V] [Module ℝ V] {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℝ) (x : ι × κ → ℝ) (K : κ → ι → V) : c • ∑ a, ∑ i, x (i, a) • K a i = ∑ p : ι × κ, x p • c • K p.2 p.1 := by
  rw [Fintype.sum_prod_type_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm c (x (i, a)) (K a i)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {θ : Fin 16 → Fin 3 → E →L[ℂ] E}

theorem theta_norm (car : ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0) (hs : ∀ b A x y, inner ℂ (θ b A x) y = inner ℂ x (θ b A y)) (s : Fin 16) (a : Fin 3) (v : E) : ‖θ s a v‖ ^ 2 = 1 / 2 * ‖v‖ ^ 2 := by
  have h1 : θ s a (θ s a v) = (1 / 2 : ℂ) • v := congrArg (fun T : E →L[ℂ] E => T v) (PairLevels.theta_half car s a)
  have h2 : inner ℂ (θ s a v) (θ s a v) = (1 / 2 : ℂ) * inner ℂ v v := by rw [hs, h1, inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  have h3 : (((‖θ s a v‖ ^ 2 : ℝ)) : ℂ) = ((1 / 2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; simpa using h2
  exact_mod_cast h3

/-- A sum of 16 pairs, each with a coefficient of modulus at most `c`. -/
theorem pairs_norm (car : ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0) (hs : ∀ b A x y, inner ℂ (θ b A x) y = inner ℂ x (θ b A y)) {w : Fin 16 → ℂ} {c : ℝ} (hw : ∀ s, ‖w s‖ ≤ c) (τ : Fin 16 → Fin 16) (a b : Fin 3) (v : E) :
    ‖∑ s, w s • θ s a (θ (τ s) b v)‖ ≤ 8 * c * ‖v‖ := by
  have h1 : ∀ s, ‖θ s a (θ (τ s) b v)‖ = 1 / 2 * ‖v‖ := fun s => by
    have h2 := theta_norm car hs s a (θ (τ s) b v)
    have h3 := theta_norm car hs (τ s) b v
    rw [h3] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [h2]; ring)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ s, ‖w s • θ s a (θ (τ s) b v)‖ ≤ ∑ _s : Fin 16, c * (1 / 2 * ‖v‖) := Finset.sum_le_sum fun s _ => by
        rw [norm_smul, h1]; exact mul_le_mul_of_nonneg_right (hw s) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

theorem defect_sub {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] {ν b : ℝ} (hν : 0 ≤ ν) {n : ℕ} {T T₀ : A} (hT : ‖T‖ + n * ν ≤ b) (hT₀ : ‖T₀‖ + n * ν ≤ b) :
    ‖aeval T ((X - C (-(n * ν))) * Levels.filter ν n) - aeval T₀ ((X - C (-(n * ν))) * Levels.filter ν n)‖ ≤ Levels.normal ν n * ((n + 1) * b ^ n * ‖T - T₀‖) := by
  have hb0 : 0 ≤ b := le_trans (by positivity) hT
  have e1 : (X - C (-(n * ν))) * Levels.filter ν n = C (∏ j ∈ Finset.range n, (-(2 * (j + 1 : ℝ) * ν)))⁻¹ * Levels.ladder ν (-(n * ν)) (n + 1) := by
    unfold Levels.filter; rw [Levels.ladder_succ]; ring
  rw [e1, map_mul, map_mul, aeval_C, aeval_C, ← mul_sub]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_algebraMap', Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := Levels.ladder_lipschitz (μ := ν) (a := -(n * ν)) hb0 (n + 1) (fun j hj => Levels.factor_le hν hT (Nat.lt_succ_iff.mp hj)) fun j hj => Levels.factor_le hν hT₀ (Nat.lt_succ_iff.mp hj)
  rw [Nat.add_sub_cancel] at h1
  push_cast at h1; exact h1

theorem near_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (s : E) {Tu Tv : E →L[ℝ] E} {g z e : ℝ} (hu : ‖Tu‖ + (16 : ℕ) * μ ≤ 72) (hv : ‖Tv‖ + (16 : ℕ) * μ ≤ 72) (hd : ‖Tu - Tv‖ ≤ 360 * g)
    (he : e = -((16 : ℕ) * μ)) (p1 : ‖aeval Tv (Levels.filter μ 16) s‖ = z) (p2 : aeval Tv ((X - C e) * Levels.filter μ 16) s = 0) :
    z - Levels.normal μ 16 * (16 * 72 ^ 15 * 360) * ‖s‖ * g ≤ ‖aeval Tu (Levels.filter μ 16) s‖ ∧ ‖aeval Tu ((X - C e) * Levels.filter μ 16) s‖ ≤ Levels.normal μ 16 * (17 * 72 ^ 16 * 360) * ‖s‖ * g := by
  have hn0 : 0 ≤ Levels.normal μ 16 := abs_nonneg _
  constructor
  · have h3 : ‖aeval Tu (Levels.filter μ 16) s - aeval Tv (Levels.filter μ 16) s‖ ≤ Levels.normal μ 16 * (16 * 72 ^ 15 * 360) * ‖s‖ * g := by
      have h4 := Levels.filter_lipschitz μ_pos.le (n := 16) hu hv
      rw [← _root_.sub_apply]
      calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (Levels.normal μ 16 * (16 * 72 ^ 15 * (360 * g))) * ‖s‖ :=
          mul_le_mul_of_nonneg_right (h4.trans (mul_le_mul_of_nonneg_left (by push_cast; exact mul_le_mul_of_nonneg_left hd (by norm_num)) hn0)) (norm_nonneg _)
        _ = _ := by ring
    have h5 := norm_sub_norm_le (aeval Tv (Levels.filter μ 16) s) (aeval Tu (Levels.filter μ 16) s)
    rw [norm_sub_rev, p1] at h5
    linarith
  · have h4 := defect_sub μ_pos.le (n := 16) hu hv
    rw [← he] at h4
    rw [← sub_zero (aeval Tu ((X - C e) * Levels.filter μ 16) s), ← p2, ← _root_.sub_apply]
    calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Levels.normal μ 16 * (17 * 72 ^ 16 * (360 * g))) * ‖s‖ := by
        refine mul_le_mul_of_nonneg_right (h4.trans (mul_le_mul_of_nonneg_left ?_ hn0)) (norm_nonneg _)
        have e17 : (((16 : ℕ) : ℝ) + 1) = 17 := by norm_num
        rw [e17]
        exact mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = _ := by ring

/-- The part of the field along one coordinate. -/
def along₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (K : Fin 3 → Fin 9 → E →L[ℂ] E) (p : SpaceIndex × ColorIndex 2) : E →L[ℝ] E := μ • (K p.2 p.1).restrictScalars ℝ

/-- A field linear in `x`, with sixteen pairs in each direction. -/
theorem field_package {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Fin 3 → Fin 9 → E →L[ℂ] E} (hK : ∀ a i v, ‖K a i v‖ ≤ 16 * ‖v‖) {f : Boson 2 → E →L[ℝ] E} (hf : ∀ x v, f x v = μ • ∑ a, ∑ i, x (i, a) • K a i v) :
    (∀ x, f x = ∑ p, x p • along₁ K p) ∧ (∀ p, ‖along₁ K p‖ ≤ 16 * μ) ∧ (∀ x, ‖f x‖ ≤ 60 * ‖x‖) ∧ (∀ x y, f (x - y) = f x - f y) ∧ (∀ (t : ℝ) x, f (t • x) = t • f x) := by
  have h1 : ∀ x, f x = ∑ p, x p • along₁ K p := fun x => by
    ext1 v
    rw [hf, _root_.sum_apply, double_sum μ (fun p => x p) fun a i => K a i v]; rfl
  have h2 : ∀ p, ‖along₁ K p‖ ≤ 16 * μ := fun p =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) μ_pos.le) fun v => by
      change ‖μ • K p.2 p.1 v‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg μ_pos.le]
      calc μ * _ ≤ μ * (16 * ‖v‖) := mul_le_mul_of_nonneg_left (hK _ _ v) μ_pos.le
        _ = _ := by ring
  refine ⟨h1, h2, fun x => ?_, lin_sub h1, lin_smul h1⟩
  have h3 : ‖f x‖ ≤ (∑ p : SpaceIndex × ColorIndex 2, |x p|) * (16 * μ) := by
    rw [h1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h2 p) (abs_nonneg _)
  have h4 : (∑ p : SpaceIndex × ColorIndex 2, |x p|) ^ 2 ≤ 27 * ‖x‖ ^ 2 := by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun p => |x p|)).trans ?_
    rw [EuclideanSpace.norm_sq_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact le_of_eq (by simp only [sq_abs, Real.norm_eq_abs]; norm_num [colorDim])
  refine h3.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  calc ((∑ p : SpaceIndex × ColorIndex 2, |x p|) * (16 * μ)) ^ 2 = (∑ p : SpaceIndex × ColorIndex 2, |x p|) ^ 2 * (256 * (μ * μ)) := by ring
    _ ≤ 27 * ‖x‖ ^ 2 * (256 * (μ * μ)) := mul_le_mul_of_nonneg_right h4 (by rw [μ_sq]; norm_num)
    _ ≤ (60 * ‖x‖) ^ 2 := by rw [μ_sq]; nlinarith [sq_nonneg ‖x‖]

/-- Bound for `‖T‖ + 16 μ`, `T` the field at a point of the unit ball. -/
theorem unit_le {a b : ℝ} (h : a ≤ 60 * b) (hb : b ≤ 1) : a + (16 : ℕ) * μ ≤ 72 := by
  have h2 : μ ≤ 3 / 4 := by nlinarith [μ_sq, μ_pos]
  push_cast; linarith

/-- The relative distance to rank one, `√V/‖x‖²`. -/
def gap (x : Boson 2) : ℝ := Real.sqrt (ValleyForm.V x) / ‖x‖ ^ 2

theorem gap_nonneg (x : Boson 2) : 0 ≤ gap x := by unfold gap; positivity

theorem close {x v : Boson 2} (hd : ‖‖x‖⁻¹ • x - v‖ ^ 2 ≤ 36 * ValleyForm.V x / ‖x‖ ^ 4) : ‖‖x‖⁻¹ • x - v‖ ≤ 6 * gap x := by
  have h : (6 * gap x) ^ 2 = 36 * ValleyForm.V x / ‖x‖ ^ 4 := by
    unfold gap
    rw [mul_pow, div_pow, Real.sq_sqrt (FCP.ColourNet.V_nonneg x), ← pow_mul]; ring
  exact (abs_le_of_sq_le_sq' (hd.trans h.ge) (mul_nonneg (by norm_num) (gap_nonneg x))).2

/-- The properties of the field and the vector that the analysis uses. -/
structure Pack {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (K : Fin 3 → Fin 9 → E →L[ℂ] E) (f : Boson 2 → E →L[ℝ] E) (s : E) (z e : ℝ) : Prop where
  hK : ∀ a i v, ‖K a i v‖ ≤ 16 * ‖v‖
  hf : ∀ x v, f x v = μ • ∑ a, ∑ i, x (i, a) • K a i v
  hs : s ≠ 0
  hz : 0 < z
  he : e = -((16 : ℕ) * μ)
  hr : ∀ (n : Fin 9 → ℝ) (q : Fin 3 → ℝ), ∑ i, n i ^ 2 = 1 → ∑ b, q b ^ 2 = 1 → ‖aeval (f (FrameField.valley 1 n q)) (Levels.filter μ 16) s‖ = z ∧ aeval (f (FrameField.valley 1 n q)) ((X - C e) * Levels.filter μ 16) s = 0

/-- Near rank one, for any field with the package. -/
theorem near_package {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Fin 3 → Fin 9 → E →L[ℂ] E} (hK : ∀ a i v, ‖K a i v‖ ≤ 16 * ‖v‖) {f : Boson 2 → E →L[ℝ] E} (hf : ∀ x v, f x v = μ • ∑ a, ∑ i, x (i, a) • K a i v)
    {s : E} (hs : s ≠ 0) {z e : ℝ} (he : e = -((16 : ℕ) * μ))
    (hr : ∀ (n : Fin 9 → ℝ) (q : Fin 3 → ℝ), ∑ i, n i ^ 2 = 1 → ∑ b, q b ^ 2 = 1 → ‖aeval (f (FrameField.valley 1 n q)) (Levels.filter μ 16) s‖ = z ∧ aeval (f (FrameField.valley 1 n q)) ((X - C e) * Levels.filter μ 16) s = 0) (x : Boson 2) (hx : x ≠ 0) :
    z - Levels.normal μ 16 * (16 * 72 ^ 15 * 360) * ‖s‖ * gap x ≤ ‖aeval (f (‖x‖⁻¹ • x)) (Levels.filter μ 16) s‖ ∧ ‖aeval (f (‖x‖⁻¹ • x)) ((X - C e) * Levels.filter μ 16) s‖ ≤ Levels.normal μ 16 * (17 * 72 ^ 16 * 360) * ‖s‖ * gap x := by
  have hnt : Nontrivial E := ⟨s, 0, hs⟩
  obtain ⟨-, -, hb, hsub, -⟩ := field_package hK hf
  obtain ⟨n, q, hn, hq, hd⟩ := RankOne.rank_one x hx
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu1 : ‖‖x‖⁻¹ • x‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
  have hv1 : ‖FrameField.valley 1 n q‖ ≤ 1 := (RankOne.valley_norm n q hn hq).le
  have hd2 : ‖f (‖x‖⁻¹ • x) - f (FrameField.valley 1 n q)‖ ≤ 360 * gap x := by
    rw [← hsub]
    have h1 := hb (‖x‖⁻¹ • x - FrameField.valley 1 n q)
    have h2 := close hd
    linarith
  exact near_of s (unit_le (hb _) hu1) (unit_le (hb _) hv1) hd2 he (hr n q hn hq).1 (hr n q hn hq).2
end Generic

open private normalizedComposition from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaAnchor

theorem symm (b : Fin 16) (A : Fin 3) (x y : Fermion 2) : inner ℂ ((M).theta b A x) y = inner ℂ x ((M).theta b A y) := ((M).theta_selfAdjoint b A).isSymmetric x y

theorem sign_norm (r : Fin 9) (i : Fin 16) : ‖Complex.I * ((pythonRowSign r i : ℝ) : ℂ) * 2‖ ≤ 2 := by
  have h : (pythonRowSign r i : ℝ) = 1 ∨ (pythonRowSign r i : ℝ) = -1 := by
    unfold pythonRowSign
    dsimp only
    split_ifs <;> norm_num
  rcases h with h | h <;> rw [h] <;> simp

theorem K_bound (a : Fin 3) (i : Fin 9) (v : Fermion 2) : ‖originalTrialK M a i v‖ ≤ 16 * ‖v‖ := by
  have h : originalTrialK M a i v = ∑ s : Fin 16, (Complex.I * ((pythonRowSign i s : ℝ) : ℂ) * 2) • (M).theta s (a + 1 : TrialColor) ((M).theta (pythonRowTarget i s) (a + 2 : TrialColor) v) := by
    unfold originalTrialK
    simp only [_root_.sum_apply, _root_.smul_apply, sourceGamma_entry, normalizedComposition]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (pythonRowTarget i s) (fun t _ h => by rw [ite_eq_right (Ne.symm h), Complex.ofReal_zero, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, smul_smul, smul_smul]
  rw [h]
  exact (pairs_norm car symm (sign_norm i) (pythonRowTarget i) _ _ v).trans (by linarith)

def KM (a : Fin 3) (i : Fin 9) : Fermion 2 →L[ℂ] Fermion 2 := originalTrialK M a i

theorem field_K (x : Boson 2) (v : Fermion 2) : Y x v = μ • ∑ a, ∑ i, x (i, a) • KM a i v := by
  rw [field_eq]
  unfold coreY coreZ
  rw [_root_.smul_apply, _root_.sum_apply]
  refine congrArg (fun z : Fermion 2 => μ • z) (Finset.sum_congr rfl fun a _ => ?_)
  rw [_root_.sum_apply]; rfl

set_option linter.defProp false in
def package := field_package K_bound field_K

/-- **Explicit bound of the field.** -/
theorem Y_bound (x : Boson 2) : ‖Y x‖ ≤ 60 * ‖x‖ := package.2.2.1 x

/-! ### Near rank one. -/

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed

def cL : ℝ := Levels.normal μ 16 * (16 * 72 ^ 15 * 360) * ‖s₀‖
def cP : ℝ := Levels.normal μ 16 * (17 * 72 ^ 16 * 360) * ‖s₀‖

/-- **Near rank one**, at every `x ≠ 0`. -/
theorem near (x : Boson 2) (hx : x ≠ 0) :
    z₀ - cL * gap x ≤ ‖Zp (‖x‖⁻¹ • x)‖ ∧ ‖Z ((X - C Channel.e₀) * P) (‖x‖⁻¹ • x)‖ ≤ cP * gap x :=
  near_package K_bound field_K FCP.BFSSFixed52Independent.original_fixed52_seed_ne_zero e₀_eq rank_one_point x hx

/-- The original field and the invariant fermion vector have these properties. -/
theorem pack : Pack KM Y s₀ z₀ Channel.e₀ := ⟨K_bound, field_K, FCP.BFSSFixed52Independent.original_fixed52_seed_ne_zero, z₀_pos, e₀_eq, rank_one_point⟩

#print axioms Y_bound
#print axioms pack
#print axioms near
end
end FCP.FieldBound
