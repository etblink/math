import GaussianGap

/-! LOCAL CANDIDATE, not qualified. Obligation D3 of `PROOF_OBLIGATION_ODD`: two general facts on functions.

`half_flow`: a function with `Df(x)(Ax) + ¼ Σ B f(x) = μ f(x)` for all `x`, where the `B` commute and have square `-1`, satisfies an exact identity for the turn by `π`. No exponentials of operators, no generated module.
`skew_average`: a linear field without radial and without diagonal part has no effect on a Gaussian average. -/
set_option autoImplicit false

namespace FCP.HalfTurnFlow
noncomputable section
open MeasureTheory FCP.GaussianGap

section Flow
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- One factor of the turn: `cos(t/4) + sin(t/4) B`. -/
def factor (t : ℝ) (B : Module.End ℂ F) : Module.End ℂ F := (Real.cos (t / 4) : ℂ) • 1 + (Real.sin (t / 4) : ℂ) • B

omit [FiniteDimensional ℂ F] in
theorem factor_apply (t : ℝ) (B : Module.End ℂ F) (y : F) : factor t B y = (Real.cos (t / 4) : ℂ) • y + (Real.sin (t / 4) : ℂ) • B y := rfl

theorem linear_deriv (B : Module.End ℂ F) {φ : ℝ → F} {φ' : F} {t : ℝ} (h : HasDerivAt φ φ' t) : HasDerivAt (fun s => B (φ s)) (B φ') t :=
  ((LinearMap.toContinuousLinearMap B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- **The turn, one commuting factor after the other.** -/
theorem flow (μ : ℂ) : ∀ l : List (Module.End ℂ F), (∀ B ∈ l, B * B = -1) → l.Pairwise (fun B B' => B * B' = B' * B) →
    ∀ φ : ℝ → F, (∀ t, HasDerivAt φ (μ • φ t - (1 / 4 : ℂ) • l.sum (φ t)) t) → ∀ t, (l.reverse.map (factor t)).prod (φ t) = Complex.exp (μ * t) • φ 0 := by
  intro l; induction l with
  | nil =>
    intro _ _ φ h t
    have h1 : ∀ t, HasDerivAt (fun s : ℝ => Complex.exp (-(μ * s)) • φ s) 0 t := fun t => by
      have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-(μ * s))) (Complex.exp (-(μ * t)) * -μ) t := by
        have h3 : HasDerivAt (fun s : ℝ => -(μ * (s : ℂ))) (-μ) t := by
          have h4 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
          have h5 := (h4.const_mul μ).neg
          rw [mul_one] at h5; exact h5
        exact h3.cexp
      have h3 := h2.smul (h t)
      refine h3.congr_deriv ?_
      simp only [List.sum_nil, LinearMap.zero_apply]; module
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) t 0
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul] at h2
    rw [← h2, smul_smul, ← Complex.exp_add]; simp
  | cons B l ih =>
    intro hs hp φ h t
    rw [List.pairwise_cons] at hp
    have hB : ∀ y, B (B y) = -y := fun y => congrArg (fun T : Module.End ℂ F => T y) (hs B List.mem_cons_self)
    have hc : ∀ y, l.sum (B y) = B (l.sum y) := fun y => by
      have : ∀ l' : List (Module.End ℂ F), (∀ B' ∈ l', B * B' = B' * B) → l'.sum * B = B * l'.sum := fun l' => by
        induction l' with
        | nil => intro _; simp
        | cons x l' ih' => intro h'; rw [List.sum_cons, add_mul, mul_add, h' x List.mem_cons_self, ih' fun y hy => h' y (List.mem_cons_of_mem _ hy)]
      exact congrArg (fun T : Module.End ℂ F => T y) (this l hp.1)
    have key := ih (fun B' h' => hs B' (List.mem_cons_of_mem _ h')) hp.2 (fun s => factor s B (φ s)) (fun s => by
      have c1 : HasDerivAt (fun s : ℝ => ((Real.cos (s / 4) : ℝ) : ℂ)) ((-(Real.sin (s / 4)) * (1 / 4) : ℝ) : ℂ) s := ((Real.hasDerivAt_cos _).comp s ((hasDerivAt_id s).div_const 4)).ofReal_comp
      have c2 : HasDerivAt (fun s : ℝ => ((Real.sin (s / 4) : ℝ) : ℂ)) ((Real.cos (s / 4) * (1 / 4) : ℝ) : ℂ) s := ((Real.hasDerivAt_sin _).comp s ((hasDerivAt_id s).div_const 4)).ofReal_comp
      have h1 := (c1.smul (h s)).add (c2.smul (linear_deriv B (h s)))
      refine h1.congr_deriv ?_
      simp only [factor_apply, List.sum_cons, LinearMap.add_apply, map_sub, map_add, map_smul, hB, hc]
      push_cast; module) t
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, Module.End.mul_apply, key]
    congr 1
    rw [factor_apply]; simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The half-turn on functions.** `x + 2 A² x` is the point turned by `π`. -/
theorem half_flow {A : E →L[ℝ] E} (hA : ∀ x, A (A (A x)) = -A x) {f : E → F} (hf : Differentiable ℝ f) {μ : ℂ} {l : List (Module.End ℂ F)} (hs : ∀ B ∈ l, B * B = -1) (hp : l.Pairwise (fun B B' => B * B' = B' * B))
    (h : ∀ x, fderiv ℝ f x (A x) + (1 / 4 : ℂ) • l.sum (f x) = μ • f x) (x : E) : (l.reverse.map (factor Real.pi)).prod (f (x + (2 : ℝ) • A (A x))) = Complex.exp (μ * Real.pi) • f x := by
  let y : ℝ → E := fun t => x + (1 - Real.cos t) • A (A x) + Real.sin t • A x
  have hy : ∀ t, HasDerivAt y (A (y t)) t := fun t => by
    have h1 := ((((Real.hasDerivAt_cos t).const_sub 1).smul_const (A (A x))).const_add x).add ((Real.hasDerivAt_sin t).smul_const (A x))
    refine h1.congr_deriv ?_
    simp only [y, map_add, map_smul, hA]; module
  have key := flow μ l hs hp (fun t => f (y t)) (fun t => by
    have h1 := (hf (y t)).hasFDerivAt.comp_hasDerivAt t (hy t)
    refine h1.congr_deriv ?_
    rw [← h (y t)]; module) Real.pi
  have e1 : y Real.pi = x + (2 : ℝ) • A (A x) := by simp only [y, Real.cos_pi, Real.sin_pi]; module
  have e0 : y 0 = x := by simp only [y, Real.cos_zero, Real.sin_zero]; module
  simp only [e0, e1] at key
  exact key

omit [FiniteDimensional ℂ F] in
theorem factor_pi (B : Module.End ℂ F) : factor Real.pi B = ((√2 / 2 : ℝ) : ℂ) • (1 + B) := by
  unfold factor; rw [Real.cos_pi_div_four, Real.sin_pi_div_four, smul_add]

omit [FiniteDimensional ℂ F] in
theorem factor_prod (l : List (Module.End ℂ F)) : (l.map (factor Real.pi)).prod = (((√2 / 2 : ℝ) : ℂ) ^ l.length) • (l.map fun B => 1 + B).prod := by
  induction l with
  | nil => simp
  | cons B l ih => rw [List.map_cons, List.prod_cons, ih, factor_pi, List.map_cons, List.prod_cons, List.length_cons, smul_mul_smul_comm, pow_succ']
end Flow

section Average
variable {κ : Type*} [Fintype κ] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "V" => EuclideanSpace ℝ κ

/-- **A linear field without radial part does not change a Gaussian average.** -/
theorem skew_average {B : V →L[ℝ] V} (hB : ∀ z, inner ℝ (B z) z = 0) (ω : ℝ) {h : V → F} (hh : ContDiff ℝ 1 h) (hs : HasCompactSupport h) : ∫ z, g ω z • fderiv ℝ h z (B z) = 0 := by
  classical
  let e : κ → V := fun k => EuclideanSpace.single k 1
  have ez : ∀ z : V, z = ∑ k, z k • e k := fun z => by ext i; simp [e, Finset.sum_apply, Pi.single_apply]
  have es : ∀ (z : V) k, inner ℝ z (e k) = z k := fun z k => by rw [PiLp.inner_apply]; simp [e]
  let w : κ → V → ℝ := fun k z => g ω z * B z k
  have hg : ContDiff ℝ 1 (g ω : V → ℝ) := by unfold g; exact ((contDiff_const.mul (contDiff_norm_sq ℝ))).exp
  have hw : ∀ k, ContDiff ℝ 1 (w k) := fun k => hg.mul ((EuclideanSpace.proj (𝕜 := ℝ) k : V →L[ℝ] ℝ).contDiff.comp B.contDiff)
  have gd : ∀ (z v : V), fderiv ℝ (g ω : V → ℝ) z v = -ω * inner ℝ z v * g ω z := fun z v => by
    have h1 : HasFDerivAt (g ω : V → ℝ) (g ω z • ((-(ω / 2)) • ((2 : ℕ) • innerSL ℝ z))) z := by
      unfold g; exact ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul _).exp
    rw [h1.fderiv]; simp; ring
  have wd : ∀ k z, fderiv ℝ (w k) z (e k) = g ω z * B (e k) k - ω * g ω z * (z k * B z k) := fun k z => by
    have h1 : HasFDerivAt (fun z : V => B z k) ((EuclideanSpace.proj (𝕜 := ℝ) k : V →L[ℝ] ℝ).comp B) z := ((EuclideanSpace.proj (𝕜 := ℝ) k : V →L[ℝ] ℝ).comp B).hasFDerivAt
    have h2 : fderiv ℝ (fun z => g ω z * B z k) z = _ := ((hg.differentiable one_ne_zero z).hasFDerivAt.mul h1).fderiv
    change fderiv ℝ (fun z => g ω z * B z k) z (e k) = _
    rw [h2]
    simp only [add_apply, smul_apply, smul_eq_mul, gd]
    rw [es]; change g ω z * B (e k) k + _ = _; ring
  have ic : ∀ {φ : V → F}, Continuous φ → HasCompactSupport φ → Integrable φ := fun a b => a.integrable_of_hasCompactSupport b
  have hd : ∀ k, HasCompactSupport fun z => fderiv ℝ h z (e k) := fun k => (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun T : V →L[ℝ] F => T (e k)) rfl
  have hdc : ∀ k, Continuous fun z => fderiv ℝ h z (e k) := fun k => (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have wdc : ∀ k, Continuous fun z => fderiv ℝ (w k) z (e k) := fun k => ((hw k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have parts : ∀ k, ∫ z, w k z • fderiv ℝ h z (e k) = -∫ z, fderiv ℝ (w k) z (e k) • h z := fun k =>
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (ic ((wdc k).smul hh.continuous) hs.smul_left) (ic ((hw k).continuous.smul (hdc k)) (hd k).smul_left)
      (ic ((hw k).continuous.smul hh.continuous) hs.smul_left) (fun x _ => (hw k).differentiable one_ne_zero x) (fun x _ => hh.differentiable one_ne_zero x)
  have e1 : ∀ z, g ω z • fderiv ℝ h z (B z) = ∑ k, w k z • fderiv ℝ h z (e k) := fun z => by
    nth_rewrite 1 [ez (B z)]
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_smul]
  have i1 : ∀ k, Integrable fun z => w k z • fderiv ℝ h z (e k) := fun k => ic ((hw k).continuous.smul (hdc k)) (hd k).smul_left
  have i2 : ∀ k, Integrable fun z => fderiv ℝ (w k) z (e k) • h z := fun k => ic ((wdc k).smul hh.continuous) hs.smul_left
  have h3 : ∫ z, ∑ k, w k z • fderiv ℝ h z (e k) = -∫ z, ∑ k, fderiv ℝ (w k) z (e k) • h z := by
    rw [integral_finsetSum _ fun k _ => i1 k, integral_finsetSum _ fun k _ => i2 k, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => parts k
  simp only [e1]
  rw [h3, neg_eq_zero]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
  have h0 : ∀ k, B (e k) k = 0 := fun k => by have := hB (e k); rwa [es] at this
  have h1 : ∑ k, z k * B z k = 0 := by have := hB z; rwa [PiLp.inner_apply] at this
  change ∑ k, fderiv ℝ (w k) z (e k) • h z = 0
  simp only [wd, h0, mul_zero, zero_sub]
  rw [← Finset.sum_smul, Finset.sum_neg_distrib, ← Finset.mul_sum, h1, mul_zero, neg_zero, zero_smul]
end Average

#print axioms half_flow
#print axioms factor_prod
#print axioms skew_average
end
end FCP.HalfTurnFlow
