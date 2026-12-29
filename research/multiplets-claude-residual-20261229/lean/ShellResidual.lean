import Homogeneous
import ShellPenalty
import Trial

/-! LOCAL CANDIDATE, not qualified. **The direct residual, generic.** `φ` is the trial of `Trial`, for any field `f` with the package `Data`, and `A` a smooth family of operators, homogeneous
of degree `d+2`, whose commutator with the field satisfies `‖[f x, A x] v‖ ≤ N r^(d+1) √V ‖v‖`.

* `H_product`: `(H − κ)(Aφ) = A (H − κ)φ − Σ (∂A)(∂φ) − ½ (ΔA) φ + [f, A] φ`.
* `residual_bound`: on the support, `‖(H − κ)(Aφ)‖ ≤ e^{-G}(1+G)² K (4L)^(d+2)/√L`.
* `residual_integral`: on a good shell, `∫ ‖(H − κ)(Aφ)‖² ≤ K' L^(2(d+2)) / L · mass`.

No first-order charge estimate, no division by the radius. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FCP.ShellResidual
noncomputable section
open LineCalc PotentialCalc PhaseCalc FilterCalc FieldBound PairLevels PointEstimate ShellMass Exponent Trial Homogeneous ShellPenalty Finset MeasureTheory
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### The product rule. -/

theorem first {A : B → E →L[ℝ] E} {φ : B → E} (hA : Differentiable ℝ A) (hφ : Differentiable ℝ φ) (v x : B) :
    fderiv ℝ (fun y => A y (φ y)) x v = A x (fderiv ℝ φ x v) + fderiv ℝ A x v (φ x) := by
  rw [((hA x).hasFDerivAt.clm_apply (hφ x).hasFDerivAt).fderiv]; simp

theorem second {A : B → E →L[ℝ] E} {φ : B → E} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v x : B) :
    fderiv ℝ (fun y => fderiv ℝ (fun y => A y (φ y)) y v) x v =
      A x (fderiv ℝ (fun y => fderiv ℝ φ y v) x v) + (2 : ℝ) • fderiv ℝ A x v (fderiv ℝ φ x v) + fderiv ℝ (fun y => fderiv ℝ A y v) x v (φ x) := by
  have dA := hA.differentiable (by simp)
  have dφ := hφ.differentiable (by simp)
  have dA' := (deriv_smooth hA v).differentiable (by simp)
  have dφ' := (deriv_smooth hφ v).differentiable (by simp)
  rw [funext fun y => first dA dφ v y, fderiv_fun_add ((dA.clm_apply dφ') x) ((dA'.clm_apply dφ) x), _root_.add_apply, first dA dφ', first dA' dφ, two_smul]
  abel

/-- **The product rule for the Schrödinger operator.** -/
theorem H_product {f A : B → E →L[ℝ] E} {φ : B → E} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (κ : ℝ) (x : B) :
    H f (fun y => A y (φ y)) x - κ • A x (φ x) = A x (H f φ x - κ • φ x) - ∑ p, fderiv ℝ A x (e p) (fderiv ℝ φ x (e p))
      - (1 / 2 : ℝ) • ∑ p, fderiv ℝ (fun y => fderiv ℝ A y (e p)) x (e p) (φ x) + (f x (A x (φ x)) - A x (f x (φ x))) := by
  unfold H
  rw [sum_congr rfl fun p _ => second hA hφ (e p) x]
  simp only [sum_add_distrib, ← smul_sum, map_sub, map_add, map_smul, map_sum]
  module

/-! ### The trial and its first derivatives. -/
variable {K : Fin 3 → Fin 9 → E →L[ℂ] E} {f : B → E →L[ℝ] E} {s : E} {z b q : ℝ}

theorem size_nonneg (s : E) : 0 ≤ size ‖s‖ := mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (norm_nonneg _)

/-- `‖φ‖ ≤ S e^{-G}` and `Σ ‖∂φ‖ ≤ S (27 c₁ + 441) e^{-G} (1+G) √r`. -/
theorem trial_first (h : Data K f s z b q) {a₁ a₂ : ℝ} (ha : ∀ t, |deriv Cutoff.χ t| ≤ a₁ ∧ |deriv (deriv Cutoff.χ) t| ≤ a₂) (k : ℝ) {L : ℝ} (hL : 2 ≤ L) {x : B} (hx : 1 ≤ ‖x‖) :
    ‖Φ f s k L x‖ ≤ size ‖s‖ * Real.exp (-G x) ∧
    ∑ p, ‖fderiv ℝ (Φ f s k L) x (e p)‖ ≤ size ‖s‖ * (27 * (|k| + a₁) + 441) * (Real.exp (-G x) * (1 + G x) * Real.sqrt ‖x‖) := by
  have hnt : Nontrivial E := ⟨s, 0, h.hs⟩
  have hL0 : 0 < L := by linarith
  have hr : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hr
  obtain ⟨hsum, hA, hb, -, -⟩ := field_package h.hK h.hf
  obtain ⟨Z₁, Z₂, d1, d2⟩ := filtered_calc hsum hb (fun p => (hA p).trans (by linarith [μ_le])) s
  let β : ℂ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ
  have hβ : ∀ (z : ℂ) (v : E), β z v = z • v := fun _ _ => rfl
  have D : D2 (Φ f s k L) _ _ := (u_D2 (fun r (_ : r > 0) => Cutoff.c_deriv k L r) (fun r _ => Cutoff.c'_deriv k L r)).bilin β d1
  have der := fun p => (fderiv_eq D (contDiff_infty.mp (Φ_smooth h.smooth s k hL0) 2) hx0 p).1
  have hc := Cutoff.c_le k L ‖x‖
  have hc' := Cutoff.c'_le ha k (by linarith : 1 ≤ L) ‖x‖
  have hg := G_nonneg x
  have he := (Real.exp_pos (-G x)).le
  have hS := size_nonneg s
  have h1 : 1 ≤ Real.sqrt ‖x‖ := Real.one_le_sqrt.mpr hx
  have hc1 : 0 ≤ |k| + a₁ := (norm_nonneg _).trans hc'
  have hu : ‖u (Cutoff.c k L) x‖ ≤ Real.exp (-G x) := by
    unfold u; rw [norm_smul, Real.norm_of_nonneg he]; exact mul_le_of_le_one_right he hc
  obtain ⟨z0, zp⟩ := d2 x hx0
  constructor
  · change ‖u (Cutoff.c k L) x • Zv f s x‖ ≤ _
    rw [norm_smul, mul_comm]; exact mul_le_mul z0 hu (norm_nonneg _) hS
  · have each : ∀ p, ‖fderiv ℝ (Φ f s k L) x (e p)‖ ≤ ‖u₁ (Cutoff.c k L) (Cutoff.c' k L) p x‖ * size ‖s‖ + Real.exp (-G x) * (16 * size ‖s‖) := fun p => by
      rw [der p, hβ, hβ]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]; exact mul_le_mul_of_nonneg_left z0 (norm_nonneg _)
      · rw [norm_smul]; exact mul_le_mul hu (((zp p).1).trans (div_le_self (by positivity) hx)) (norm_nonneg _) he
    have su := sum_u₁ (c := Cutoff.c k L) (c' := Cutoff.c' k L) hx hc hc'
    have w1 : 1 ≤ (1 + G x) * Real.sqrt ‖x‖ := one_le_mul_of_one_le_of_one_le (by linarith) h1
    refine (sum_le_sum fun p _ => each p).trans ?_
    rw [sum_add_distrib, ← sum_mul, sum_const, card_ι, nsmul_eq_mul]
    calc _ ≤ Real.exp (-G x) * (27 * (|k| + a₁) + 9 * Real.sqrt ‖x‖ * (1 + G x)) * size ‖s‖ + ((27 : ℕ) : ℝ) * (Real.exp (-G x) * (16 * size ‖s‖)) := by gcongr
      _ = size ‖s‖ * Real.exp (-G x) * ((27 * (|k| + a₁) + 432) * 1 + 9 * ((1 + G x) * Real.sqrt ‖x‖)) := by push_cast; ring
      _ ≤ size ‖s‖ * Real.exp (-G x) * ((27 * (|k| + a₁) + 432) * ((1 + G x) * Real.sqrt ‖x‖) + 9 * ((1 + G x) * Real.sqrt ‖x‖)) := by gcongr
      _ = _ := by ring

theorem sqrt_V {x : B} (hx : x ≠ 0) : Real.sqrt (V x) ≤ 2 * Real.sqrt ‖x‖ * (1 + G x) := by
  have hr := norm_nonneg x
  have hg := G_nonneg x
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [V_G hx, mul_pow, mul_pow, Real.sq_sqrt hr]
  nlinarith [mul_nonneg hg hr, μ_le, mul_nonneg (sq_nonneg (G x)) hr]

/-! ### The pointwise residual. -/

/-- What is needed of the family of operators. -/
structure Family (f A : B → E →L[ℝ] E) (d : ℕ) (N : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) A
  hom : Hom (d + 2) A
  hN : 0 ≤ N
  comm : ∀ x ≠ 0, ∀ v, ‖f x (A x v) - A x (f x v)‖ ≤ N * ‖x‖ ^ (d + 1) * Real.sqrt (V x) * ‖v‖

/-- The two powers of the radius that occur, on `1 ≤ r ≤ 4L`. -/
theorem powers {r L : ℝ} (d : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 4 * L) (hL : 1 ≤ L) : r ^ (d + 2) ≤ (4 * L) ^ (d + 2) ∧ r ^ (d + 1) * Real.sqrt r ≤ (4 * L) ^ (d + 2) / Real.sqrt L ∧ r ^ d ≤ (4 * L) ^ (d + 2) / Real.sqrt L := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hs2 := Real.mul_self_sqrt (by linarith : 0 ≤ L)
  have hs1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  have hr : 0 ≤ r := by linarith
  have e : (4 * L) ^ (d + 2) = (4 * L) ^ d * (4 * L) * (4 * L) := by ring
  have p : 0 ≤ (4 * L) ^ d := by positivity
  have q : r ^ d ≤ (4 * L) ^ d := pow_le_pow_left₀ hr h2 d
  have r4 : Real.sqrt r ≤ 2 * Real.sqrt L := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  refine ⟨pow_le_pow_left₀ hr h2 _, ?_, ?_⟩
  · rw [le_div_iff₀ hs, pow_succ, e]
    calc r ^ d * r * Real.sqrt r * Real.sqrt L ≤ (4 * L) ^ d * (4 * L) * (2 * Real.sqrt L) * Real.sqrt L := by gcongr
      _ = (4 * L) ^ d * (4 * L) * (2 * (Real.sqrt L * Real.sqrt L)) := by ring
      _ ≤ _ := by rw [hs2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [le_div_iff₀ hs, e]
    have : Real.sqrt L ≤ (4 * L) * (4 * L) := by nlinarith
    calc r ^ d * Real.sqrt L ≤ (4 * L) ^ d * ((4 * L) * (4 * L)) := by gcongr
      _ = _ := by ring

/-- **The pointwise bound**, with one constant for all shells. -/
theorem residual_bound (h : Data K f s z b q) {A : B → E →L[ℝ] E} {d : ℕ} {N : ℝ} (hA : Family f A d N) (k : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 2 ≤ L → ∀ x : B, L / 2 ≤ ‖x‖ → ‖x‖ ≤ 4 * L →
    ‖H f (fun y => A y (Φ f s k L y)) x - (k ^ 2 / 2) • A x (Φ f s k L x)‖ ≤ Real.exp (-G x) * (1 + G x) ^ 2 * (C * (4 * L) ^ (d + 2) / Real.sqrt L) := by
  obtain ⟨a₁, a₂, ha1, ha2, ha⟩ := Cutoff.χ_bounds
  obtain ⟨C, hC, bA⟩ := hA.hom.bounds (fun p : Fin 9 × Fin 3 => (e p : B)) hA.smooth
  have hS := size_nonneg s
  have hq := h.hq
  have hN := hA.hN
  have hQ : 0 ≤ Q a₁ a₂ k (size ‖s‖) q := by unfold Q; positivity
  set S := size ‖s‖
  set P := S * (27 * (|k| + a₁) + 441)
  have hP : 0 ≤ P := by positivity
  refine ⟨C * Q a₁ a₂ k S q + C * P + 14 * C * S + 2 * N * S, by positivity, fun L hL x hx hx4 => ?_⟩
  have hL0 : 0 < L := by linarith
  have h1 : 1 ≤ ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨b0, bp⟩ := bA x hx0
  obtain ⟨t0, t1⟩ := trial_first h ha k hL h1
  have t2 := H_bound h ha k hL hx
  obtain ⟨p0, p1, p2⟩ := powers d h1 hx4 (by linarith)
  have hg := G_nonneg x
  have he := (Real.exp_pos (-G x)).le
  set R := (4 * L) ^ (d + 2) / Real.sqrt L
  have hR : 0 ≤ R := by positivity
  set w := Real.exp (-G x) * (1 + G x) ^ 2
  have w0 : 0 ≤ w := by positivity
  have w1 : Real.exp (-G x) * (1 + G x) ≤ w := mul_le_mul_of_nonneg_left (by nlinarith) he
  have w2 : Real.exp (-G x) ≤ w := le_mul_of_one_le_right he (by nlinarith)
  rw [H_product hA.smooth (Φ_smooth h.smooth s k hL0)]
  have e1 : ‖A x (H f (Φ f s k L) x - (k ^ 2 / 2) • Φ f s k L x)‖ ≤ w * (C * Q a₁ a₂ k S q * R) := by
    refine ((A x).le_opNorm _).trans ?_
    calc _ ≤ (C * (4 * L) ^ (d + 2)) * (w * (Q a₁ a₂ k S q / Real.sqrt L)) := mul_le_mul (b0.trans (mul_le_mul_of_nonneg_left p0 hC)) t2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have e2 : ‖∑ p, fderiv ℝ A x (e p) (fderiv ℝ (Φ f s k L) x (e p))‖ ≤ w * (C * P * R) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ p, C * ‖x‖ ^ (d + 1) * ‖fderiv ℝ (Φ f s k L) x (e p)‖ := sum_le_sum fun p _ => ((fderiv ℝ A x (e p)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bp p).1 (norm_nonneg _))
      _ = C * ‖x‖ ^ (d + 1) * ∑ p, ‖fderiv ℝ (Φ f s k L) x (e p)‖ := (mul_sum _ _ _).symm
      _ ≤ C * ‖x‖ ^ (d + 1) * (P * (Real.exp (-G x) * (1 + G x) * Real.sqrt ‖x‖)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = C * P * (Real.exp (-G x) * (1 + G x)) * (‖x‖ ^ (d + 1) * Real.sqrt ‖x‖) := by ring
      _ ≤ C * P * w * R := by gcongr
      _ = _ := by ring
  have e3 : ‖(1 / 2 : ℝ) • ∑ p, fderiv ℝ (fun y => fderiv ℝ A y (e p)) x (e p) (Φ f s k L x)‖ ≤ w * (14 * C * S * R) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have : ‖∑ p, fderiv ℝ (fun y => fderiv ℝ A y (e p)) x (e p) (Φ f s k L x)‖ ≤ 27 * (C * ‖x‖ ^ d * (S * Real.exp (-G x))) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => ((fderiv ℝ (fun y => fderiv ℝ A y (e p)) x (e p)).le_opNorm _).trans (mul_le_mul (bp p).2 t0 (norm_nonneg _) (by positivity))).trans (le_of_eq ?_))
      rw [sum_const, card_ι, nsmul_eq_mul]; push_cast; ring
    calc _ ≤ 1 / 2 * (27 * (C * ‖x‖ ^ d * (S * Real.exp (-G x)))) := mul_le_mul_of_nonneg_left this (by norm_num)
      _ ≤ 14 * (C * R * (S * w)) := by
          have : C * ‖x‖ ^ d * (S * Real.exp (-G x)) ≤ C * R * (S * w) := by gcongr
          have h0 : 0 ≤ C * R * (S * w) := by positivity
          linarith
      _ = _ := by ring
  have e4 : ‖f x (A x (Φ f s k L x)) - A x (f x (Φ f s k L x))‖ ≤ w * (2 * N * S * R) := by
    refine (hA.comm x hx0 _).trans ?_
    calc _ ≤ N * ‖x‖ ^ (d + 1) * (2 * Real.sqrt ‖x‖ * (1 + G x)) * (S * Real.exp (-G x)) := by have := sqrt_V hx0; gcongr
      _ = 2 * N * S * (Real.exp (-G x) * (1 + G x)) * (‖x‖ ^ (d + 1) * Real.sqrt ‖x‖) := by ring
      _ ≤ 2 * N * S * w * R := by gcongr
      _ = _ := by ring
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add e1 e2)) e3)) e4).trans (le_of_eq ?_))
  ring

/-! ### The integrated residual. -/

theorem product_smooth (h : Data K f s z b q) {A : B → E →L[ℝ] E} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (k : ℝ) {L : ℝ} (hL : 0 < L) : ContDiff ℝ (⊤ : ℕ∞) fun y => A y (Φ f s k L y) := hA.clm_apply (Φ_smooth h.smooth s k hL)

theorem H_cont (h : Data K f s z b q) {ψ : B → E} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : Continuous (H f ψ) := by
  have h3 : ∀ p : Fin 9 × Fin 3, Continuous fun x => fderiv ℝ (fun y => fderiv ℝ ψ y (e p)) x (e p) := fun p => (deriv_smooth (deriv_smooth hψ (e p)) (e p)).continuous
  unfold H
  exact (((continuous_finsetSum _ fun p _ => h3 p).const_smul _).add (V_continuous.smul hψ.continuous)).add (h.smooth.continuous.clm_apply hψ.continuous)

/-- `H ψ = 0` where `ψ` vanishes nearby. -/
theorem H_local {ψ : B → E} {x : B} (h0 : ∀ᶠ y in nhds x, ψ y = 0) : H f ψ x = 0 := by
  have h1 : ∀ p, fderiv ℝ (fun y => fderiv ℝ ψ y (e p)) x (e p) = 0 := fun p => by
    have h2 : (fun y => fderiv ℝ ψ y (e p)) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [h0.eventually_nhds] with y hy
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : E)) hy]; simp
    rw [h2.fderiv_eq]; simp
  unfold H
  simp only [h1, h0.self_of_nhds, sum_const_zero, smul_zero, map_zero, add_zero]

/-- A continuous function that vanishes outside a closed ball vanishes on its boundary. -/
theorem zero_boundary {ψ : B → E} (hc : Continuous ψ) {R : ℝ} (hR : 0 < R) (h : ∀ x, R < ‖x‖ → ψ x = 0) {x : B} (hx : R ≤ ‖x‖) : ψ x = 0 := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hl : Filter.Tendsto (fun t : ℝ => (1 + t) • x) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have : Continuous fun t : ℝ => (1 + t) • x := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique ((hc.tendsto x).comp hl) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  exact (h _ (by rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith)).symm

/-- **The integrated bound on a good shell.** The constant does not depend on the shell. -/
theorem residual_integral (h : Data K f s z b q) {A : B → E →L[ℝ] E} {d : ℕ} {N : ℝ} (hA : Family f A d N) (k : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, Good j → ∀ L : ℝ, L = 2 ^ (j + 3) →
    ∫ x, ‖H f (fun y => A y (Φ f s k L y)) x - (k ^ 2 / 2) • A x (Φ f s k L x)‖ ^ 2 ≤ C * (L ^ (d + 2)) ^ 2 / L * mass (G : B → ℝ) (j + 3) := by
  obtain ⟨C, hC, bd⟩ := residual_bound h hA k
  have hN₀ := N₀_pos
  have hR₀ := R₀_pos
  refine ⟨C ^ 2 * (4 ^ (d + 2)) ^ 2 * N₀ * (R₀ + 1), by positivity, fun j hg L hLj => ?_⟩
  have hL0 : 0 < L := by rw [hLj]; positivity
  have hL2 : 2 ≤ L := by
    rw [hLj]; calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (j + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e1 : L / 2 = 2 ^ (j + 2) := by rw [hLj, pow_succ]; ring
  have e2 : 4 * L = 2 ^ (j + 5) := by rw [hLj, pow_add 2 j 5, pow_add 2 j 3]; ring
  set ψ := fun x => H f (fun y => A y (Φ f s k L y)) x - (k ^ 2 / 2) • A x (Φ f s k L x) with hψ
  have sm := product_smooth h hA.smooth k hL0
  have cψ : Continuous ψ := (H_cont h sm).sub (sm.continuous.const_smul _)
  have loc : ∀ x, (∀ᶠ y in nhds x, Φ f s k L y = 0) → ψ x = 0 := fun x hx => by
    have h1 : H f (fun y => A y (Φ f s k L y)) x = 0 := H_local (hx.mono fun y hy => by rw [hy, map_zero])
    rw [hψ]; change H f (fun y => A y (Φ f s k L y)) x - (k ^ 2 / 2) • A x (Φ f s k L x) = 0
    rw [h1, hx.self_of_nhds, map_zero, smul_zero, sub_zero]
  have out : ∀ x, 4 * L < ‖x‖ → ψ x = 0 := fun x hx => loc x (by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy using Φ_high f s k hL0 (le_of_lt hy))
  have inn : ∀ x, ‖x‖ < L / 2 → ψ x = 0 := fun x hx => loc x (by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy using Φ_low f s k hL0 (le_of_lt hy))
  have up := upper (Ψ := ψ) (D := (C * (4 * L) ^ (d + 2)) ^ 2 / L) (by positivity) hg (sq_integrable cψ out) (fun x hx => ⟨by
      by_contra hc; exact hx (inn x (by rw [e1]; exact not_le.mp hc)), by
      by_contra hc; exact hx (zero_boundary cψ (by positivity) out (by rw [e2]; exact not_lt.mp hc))⟩) fun x hx => by
    by_cases hx4 : ‖x‖ ≤ 4 * L
    · have h2 := pow_le_pow_left₀ (norm_nonneg _) (bd L hL2 x (by rw [e1]; exact hx) hx4) 2
      refine h2.trans (le_of_eq ?_)
      have e3 : Real.exp (-(2 * G x)) = Real.exp (-G x) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e3, mul_pow, mul_pow, div_pow, Real.sq_sqrt hL0.le]; ring
    · rw [out x (not_le.mp hx4), norm_zero, zero_pow two_ne_zero]
      have := G_nonneg x
      positivity
  refine up.trans (le_of_eq ?_)
  rw [mul_pow 4 L]; ring

#print axioms H_product
#print axioms trial_first
#print axioms residual_bound
#print axioms residual_integral
end
end FCP.ShellResidual
