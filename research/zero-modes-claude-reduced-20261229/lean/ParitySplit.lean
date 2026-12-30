import BFSSFixed52ChargeIBPWeightS

/-! Parity splitting of the weighted charge energy, for abstract Clifford data.

Setting of `BFSSFixed52ChargeIBPWeightS.charge_ibp_s`: `E = EuclideanSpace ℝ ι`, a complex Hilbert
space `V`, constant operators `T α d` and fields `B α`. The right side of that identity is the
integral of a quadratic form in `ψ`. Here it is written as `K ψ ψ + O ψ ψ`, where

* `K` (kinetic, quartic potential, first-order weight correction) preserves parity, and
* `O` (Yukawa term `Z`, zeroth-order weight correction `C`) reverses parity,

when `B` and `u` are even and `Z` is odd. Therefore, for `ψ = f + g` with `f` even and `g` odd,

  `(1/16) Σ_α ∫ ‖x‖² ‖Q_α ψ‖² = ∫ K f f + ∫ K g g + ∫ (O f g + O g f)`   (`charge_parity`).

This is what separates the seven contraction families: same-parity section pairs carry the mass,
`τ`, `ν`, `t`, `β` families, and opposite-parity pairs carry `y` and `v`. -/

set_option linter.unusedSectionVars false

namespace FCP.ReducedTrial

open MeasureTheory SchwartzMap
open FCP.BFSSFixed52ChargeIBP FCP.BFSSFixed52ChargeIBPWeighted FCP.BFSSFixed52ChargeIBPWeightS
open scoped InnerProductSpace LineDeriv

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

local notation "E" => EuclideanSpace ℝ ι

/-- Real part of the inner product. -/
def rp (a b : V) : ℝ := RCLike.re ⟪a, b⟫_ℂ

theorem rp_add_left (a b c : V) : rp (a + b) c = rp a c + rp b c := by simp [rp, inner_add_left]
theorem rp_add_right (a b c : V) : rp a (b + c) = rp a b + rp a c := by simp [rp, inner_add_right]
theorem rp_smul_left (r : ℝ) (a b : V) : rp (r • a) b = r * rp a b := by
  rw [rp, rp, ← Complex.coe_smul, inner_smul_left]; simp
theorem rp_smul_right (r : ℝ) (a b : V) : rp a (r • b) = r * rp a b := by
  rw [rp, rp, ← Complex.coe_smul, inner_smul_right]; simp
theorem rp_self (a : V) : rp a a = ‖a‖ ^ 2 := by
  rw [rp, inner_self_eq_norm_sq]
theorem rp_comm (a b : V) : rp a b = rp b a := by rw [rp, rp, inner_re_symm]

variable {S : Type*} [Fintype S] (T : S → ι → V →L[ℂ] V)

/-- `B_e(x) = Σ_d x_d A_de − 16 x_e`, the first-order weight correction. -/
def Bt (x : E) (e : ι) : V →L[ℂ] V :=
  (∑ d : ι, (x d : ℂ) • Aop T d e) - ((16 * x e : ℝ) : ℂ) • (1 : V →L[ℂ] V)

/-- `C(x) = i Σ_d x_d Σ_α T_{αd}† B_α(x)`, the zeroth-order weight correction. -/
def Cw (B : S → E → V →L[ℂ] V) (x : E) : V →L[ℂ] V :=
  Complex.I • ∑ d : ι, (x d : ℂ) • ∑ α, ContinuousLinearMap.adjoint (T α d) ∘L B α x

/-- The parity-preserving form. -/
def K (u : E → ℝ) (f g : 𝓢(E, V)) (x : E) : ℝ :=
  ‖x‖ ^ 2 * ((1 / 2) * ∑ d : ι, rp (dpart d f x) (dpart d g x) + u x * rp (f x) (g x)) -
    (1 / 16) * ∑ e : ι, rp (f x) (Bt T x e (dpart e g x))

/-- The parity-reversing form. -/
def O (B : S → E → V →L[ℂ] V) (Z : E → V →L[ℂ] V) (f g : 𝓢(E, V)) (x : E) : ℝ :=
  (1 / Real.sqrt 2) * (‖x‖ ^ 2 * rp (f x) (Z x (g x)) - (1 / 8) * rp (f x) (Cw T B x (g x)))

theorem Bt_neg (x : E) (e : ι) : Bt T (-x) e = -Bt T x e := by
  simp only [Bt, PiLp.neg_apply, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib, mul_neg]
  abel

/-- The integrand of the weighted identity is `K + O`. -/
theorem integrand_eq (B : S → E → V →L[ℂ] V) (hB : ∀ α, (B α).HasTemperateGrowth) (u : E → ℝ)
    (Z : E → V →L[ℂ] V) (psi : 𝓢(E, V)) (x : E) :
    ‖x‖ ^ 2 * ((1 / 2 : ℝ) * ∑ d : ι, ‖dpart d psi x‖ ^ 2 + u x * ‖psi x‖ ^ 2 +
        RCLike.re ⟪psi x, ((1 / Real.sqrt 2 : ℝ) : ℂ) • Z x (psi x)⟫_ℂ) + corrS psi T hB x =
      K T u psi psi x + O T B Z psi psi x := by
  have h1 : RCLike.re ⟪psi x, ((1 / Real.sqrt 2 : ℝ) : ℂ) • Z x (psi x)⟫_ℂ =
      (1 / Real.sqrt 2) * rp (psi x) (Z x (psi x)) := by
    rw [inner_smul_right, re_ofReal_mul']; rfl
  have h2 : Cw T B x (psi x) = Complex.I • ∑ d : ι, (x d : ℂ) • Gd psi T hB d x := by
    simp [Cw, Gd_apply]
  have h3 : corrS psi T hB x = (-1 / 16) * ∑ e : ι, rp (psi x) (Bt T x e (dpart e psi x)) +
      (-1 / (8 * Real.sqrt 2)) * rp (psi x) (Cw T B x (psi x)) := by rw [h2]; rfl
  rw [h1, h3, K, O]
  simp only [rp_self]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ### Additivity -/

theorem dpart_add (d : ι) (f g : 𝓢(E, V)) (x : E) :
    dpart d (f + g) x = dpart d f x + dpart d g x := by
  rw [dpart, dpart, dpart, LineDeriv.lineDerivOp_add, add_apply]

theorem K_add (u : E → ℝ) (f g : 𝓢(E, V)) (x : E) :
    K T u (f + g) (f + g) x = K T u f f x + K T u g g x + (K T u f g x + K T u g f x) := by
  simp only [K, dpart_add, add_apply, map_add, rp_add_left, rp_add_right,
    Finset.sum_add_distrib]
  ring

theorem O_add (B : S → E → V →L[ℂ] V) (Z : E → V →L[ℂ] V) (f g : 𝓢(E, V)) (x : E) :
    O T B Z (f + g) (f + g) x =
      O T B Z f f x + O T B Z g g x + (O T B Z f g x + O T B Z g f x) := by
  simp only [O, add_apply, map_add, rp_add_left, rp_add_right]
  ring

/-! ### Parity -/

/-- `f (−x) = σ f x`. -/
def Par (σ : ℝ) (f : E → V) : Prop := ∀ x, f (-x) = σ • f x

theorem dpart_par {σ : ℝ} {f : 𝓢(E, V)} (hf : Par σ f) (d : ι) (x : E) :
    dpart d f (-x) = (-σ) • dpart d f x := by
  have h1 : HasFDerivAt (fun y : E => f (-y)) ((fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ E)) x :=
    (f.hasFDerivAt (-x)).comp x ((hasFDerivAt_id x).neg)
  have h2 : HasFDerivAt (fun y : E => f (-y)) (σ • fderiv ℝ f x) x := by
    have : (fun y : E => f (-y)) = fun y => σ • f y := funext hf
    rw [this]
    exact (f.hasFDerivAt x).const_smul σ
  have h := congrArg (fun L : E →L[ℝ] V => L (ed d)) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, smul_apply] at h
  rw [dpart_apply, dpart_apply, neg_smul, ← h, neg_neg]

theorem K_par (u : E → ℝ) (hu : ∀ x, u (-x) = u x) {σ τ : ℝ} {f g : 𝓢(E, V)}
    (hf : Par σ f) (hg : Par τ g) (x : E) : K T u f g (-x) = σ * τ * K T u f g x := by
  have h (e : ι) : rp (f (-x)) (Bt T (-x) e (dpart e g (-x))) =
      σ * τ * rp (f x) (Bt T x e (dpart e g x)) := by
    rw [hf, dpart_par hg, Bt_neg, neg_apply, ← neg_one_smul ℝ (Bt T x e _),
      ← Complex.coe_smul (-τ), map_smul, Complex.coe_smul, rp_smul_left, rp_smul_right,
      rp_smul_right]
    ring
  have h' (d : ι) : rp (dpart d f (-x)) (dpart d g (-x)) = σ * τ * rp (dpart d f x) (dpart d g x) := by
    rw [dpart_par hf, dpart_par hg, rp_smul_left, rp_smul_right]
    ring
  simp only [K, h, h', hu, norm_neg, ← Finset.mul_sum]
  rw [hf, hg, rp_smul_left, rp_smul_right]
  ring

theorem Cw_neg (B : S → E → V →L[ℂ] V) (hBe : ∀ α x, B α (-x) = B α x) (x : E) :
    Cw T B (-x) = -Cw T B x := by
  simp only [Cw, hBe, PiLp.neg_apply, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib, smul_neg]

theorem O_par (B : S → E → V →L[ℂ] V) (hBe : ∀ α x, B α (-x) = B α x) (Z : E → V →L[ℂ] V)
    (hZ : ∀ x, Z (-x) = -Z x) {σ τ : ℝ} {f g : 𝓢(E, V)} (hf : Par σ f) (hg : Par τ g) (x : E) :
    O T B Z f g (-x) = -(σ * τ) * O T B Z f g x := by
  have h (L : V →L[ℂ] V) : rp (f (-x)) ((-L) (g (-x))) = -(σ * τ) * rp (f x) (L (g x)) := by
    rw [hf, hg, neg_apply, ← neg_one_smul ℝ (L _), ← Complex.coe_smul τ,
      map_smul, Complex.coe_smul, rp_smul_left, rp_smul_right, rp_smul_right]
    ring
  rw [O, O, hZ, Cw_neg T B hBe, h, h, norm_neg]
  ring

/-! ### Integrability -/

theorem rp_int (f g : 𝓢(E, V)) : Integrable fun x => rp (f x) (g x) := (inner_integrable f g).re

theorem rp_int_s (f g : 𝓢(E, V)) : Integrable fun x : E => ‖x‖ ^ 2 * rp (f x) (g x) :=
  (rp_int f (wS normsq_tg g)).congr (Filter.Eventually.of_forall fun x => by
    simp only [wS_apply, rp_smul_right])

theorem rp_int_c (d : ι) (f g : 𝓢(E, V)) : Integrable fun x : E => x d * rp (f x) (g x) :=
  ((rp_int f (dWS normsq_tg d g)).const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun x => by
    simp only [dWS_apply, dW_normsq, rp_smul_right]
    ring)

/-- `u` in terms of `B`. -/
theorem u_rp (B : S → E → V →L[ℂ] V) (u : E → ℝ)
    (hBB : ∀ x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L B α x = ((16 * u x : ℝ) : ℂ) • 1)
    (x : E) (p q : V) : u x * rp p q = (1 / 16) * ∑ α, rp (B α x p) (B α x q) := by
  have h := congrArg (fun A : V →L[ℂ] V => rp p (A q)) (hBB x)
  have h1 : rp p ((∑ α, ContinuousLinearMap.adjoint (B α x) ∘L B α x) q) =
      ∑ α, rp (B α x p) (B α x q) := by
    simp only [rp, sum_apply, inner_sum, map_sum, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  have h2 : rp p ((((16 * u x : ℝ) : ℂ) • (1 : V →L[ℂ] V)) q) = 16 * u x * rp p q := by
    rw [smul_apply, Complex.coe_smul, rp_smul_right]; rfl
  simp only [h1, h2] at h
  linarith

theorem Bt_rp (x : E) (e : ι) (p q : V) :
    rp p (Bt T x e q) = (∑ d : ι, x d * rp p (Aop T d e q)) - 16 * (x e * rp p q) := by
  simp only [Bt, sub_apply, sum_apply,
    smul_apply, Complex.coe_smul]
  rw [sub_eq_add_neg, ← neg_one_smul ℝ, rp_add_right, rp_smul_right, rp_smul_right]
  have : rp p (∑ d : ι, x d • Aop T d e q) = ∑ d : ι, x d * rp p (Aop T d e q) := by
    rw [rp, inner_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => rp_smul_right _ _ _
  rw [this]
  change _ + -1 * (16 * x e * rp p q) = _
  ring

theorem K_int (B : S → E → V →L[ℂ] V) (hB : ∀ α, (B α).HasTemperateGrowth) (u : E → ℝ)
    (hBB : ∀ x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L B α x = ((16 * u x : ℝ) : ℂ) • 1)
    (f g : 𝓢(E, V)) : Integrable (K T u f g) := by
  have i1 := (integrable_finsetSum Finset.univ fun d _ =>
    rp_int_s (dpart d f) (dpart d g)).const_mul (1 / 2)
  have i2 := (integrable_finsetSum Finset.univ fun α _ =>
    rp_int_s (opS (hB α) f) (opS (hB α) g)).const_mul (1 / 16)
  have i3 := (integrable_finsetSum Finset.univ fun e _ =>
    (integrable_finsetSum Finset.univ fun d _ => rp_int_c d f (cop (Aop T d e) (dpart e g))).sub
      ((rp_int_c e f (dpart e g)).const_mul 16)).const_mul (1 / 16)
  refine ((i1.add i2).sub i3).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, K, u_rp B u hBB, Bt_rp, opS_apply, cop_apply,
    ← Finset.mul_sum]
  ring

theorem O_int (B : S → E → V →L[ℂ] V) (hB : ∀ α, (B α).HasTemperateGrowth) (Z : E → V →L[ℂ] V)
    (hdiv : ∀ x, ∑ d, ∑ α, ContinuousLinearMap.adjoint (T α d) ∘L fderiv ℝ (B α) x (ed d) =
      (16 * Complex.I) • Z x) (f g : 𝓢(E, V)) : Integrable (O T B Z f g) := by
  -- `Z g` is the Schwartz function `(16 i)⁻¹ Σ_d K_d g`
  have hZ (x : E) : Z x (g x) =
      cop ((16 * Complex.I)⁻¹ • (1 : V →L[ℂ] V)) (∑ d, Kd g T hB d) x := by
    have h := congrArg (fun A : V →L[ℂ] V => A (g x)) (hdiv x)
    have h' : (∑ d, Kd g T hB d) x = (16 * Complex.I) • Z x (g x) := by
      rw [sch_sum_apply]
      simp only [Kd_apply]
      simpa using h
    rw [cop_apply, h']
    change _ = (16 * Complex.I)⁻¹ • ((16 * Complex.I) • Z x (g x))
    rw [smul_smul, inv_mul_cancel₀ (by simp), one_smul]
  have hC (x : E) : rp (f x) (Cw T B x (g x)) =
      ∑ d, x d * rp (f x) (cop (Complex.I • (1 : V →L[ℂ] V)) (Gd g T hB d) x) := by
    have : Cw T B x (g x) = ∑ d : ι, x d • Complex.I • Gd g T hB d x := by
      simp only [Cw, Gd_apply, smul_apply, sum_apply,
        ContinuousLinearMap.comp_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun α _ => ?_
      rw [Complex.coe_smul, smul_comm]
    rw [this, rp, inner_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => rp_smul_right _ _ _
  have i1 := rp_int_s f (cop ((16 * Complex.I)⁻¹ • (1 : V →L[ℂ] V)) (∑ d, Kd g T hB d))
  have i2 := (integrable_finsetSum Finset.univ fun d _ =>
    rp_int_c d f (cop (Complex.I • (1 : V →L[ℂ] V)) (Gd g T hB d))).const_mul (1 / 8)
  refine ((i1.sub i2).const_mul (1 / Real.sqrt 2)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, O, hZ, hC]

/-- An integral of an odd function vanishes. -/
theorem odd_integral {h : E → ℝ} (ho : ∀ x, h (-x) = -h x) : ∫ x, h x = 0 := by
  have h1 : (∫ x, h (-x)) = ∫ x, h x := integral_neg_eq_self h volume
  simp only [ho, integral_neg] at h1
  linarith

theorem integral_add8 {a b c d a' b' c' d' : E → ℝ} (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (hd : Integrable d) (ha' : Integrable a') (hb' : Integrable b')
    (hc' : Integrable c') (hd' : Integrable d') :
    (∫ x, (a x + b x + (c x + d x) + (a' x + b' x + (c' x + d' x)))) =
      (∫ x, a x) + (∫ x, b x) + (∫ x, c x) + (∫ x, d x) + (∫ x, a' x) + (∫ x, b' x) +
        ∫ x, (c' x + d' x) := by
  rw [integral_add (f := fun x => a x + b x + (c x + d x))
      (g := fun x => a' x + b' x + (c' x + d' x)) ((ha.add hb).add (hc.add hd))
      ((ha'.add hb').add (hc'.add hd')),
    integral_add (f := fun x => a x + b x) (g := fun x => c x + d x) (ha.add hb) (hc.add hd),
    integral_add (f := fun x => a' x + b' x) (g := fun x => c' x + d' x) (ha'.add hb') (hc'.add hd'),
    integral_add ha hb, integral_add hc hd, integral_add ha' hb']
  ring

/-- **Parity splitting of the weighted charge energy.** -/
theorem charge_parity (B : S → E → V →L[ℂ] V) (hB : ∀ α, (B α).HasTemperateGrowth)
    (hBe : ∀ α x, B α (-x) = B α x) (u : E → ℝ) (hu : ∀ x, u (-x) = u x)
    (Z : E → V →L[ℂ] V) (hZ : ∀ x, Z (-x) = -Z x)
    (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (hBB : ∀ x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L B α x = ((16 * u x : ℝ) : ℂ) • 1)
    (hskew : ∀ d x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L T α d =
      -∑ α, ContinuousLinearMap.adjoint (T α d) ∘L B α x)
    (hdiv : ∀ x, ∑ d, ∑ α, ContinuousLinearMap.adjoint (T α d) ∘L fderiv ℝ (B α) x (ed d) =
      (16 * Complex.I) • Z x)
    {f g : 𝓢(E, V)} (hf : Par 1 f) (hg : Par (-1) g) :
    (1 / 16 : ℝ) * ∑ α, ∫ x : E, ‖x‖ ^ 2 *
        ‖(-Complex.I / (Real.sqrt 2 : ℂ)) • ∑ d : ι, T α d (dpart d (f + g) x) +
          B α x ((f + g) x)‖ ^ 2 =
      (∫ x, K T u f f x) + (∫ x, K T u g g x) + ∫ x, (O T B Z f g x + O T B Z g f x) := by
  have iK (a b : 𝓢(E, V)) := K_int T B hB u hBB a b
  have iO (a b : 𝓢(E, V)) := O_int T B hB Z hdiv a b
  have hK (a b : 𝓢(E, V)) (h : ∀ x, K T u a b (-x) = -K T u a b x) := odd_integral h
  have hO (a b : 𝓢(E, V)) (h : ∀ x, O T B Z a b (-x) = -O T B Z a b x) := odd_integral h
  have k1 := hK f g fun x => by rw [K_par T u hu hf hg]; ring
  have k2 := hK g f fun x => by rw [K_par T u hu hg hf]; ring
  have o1 := hO f f fun x => by rw [O_par T B hBe Z hZ hf hf]; ring
  have o2 := hO g g fun x => by rw [O_par T B hBe Z hZ hg hg]; ring
  -- the two integrals on the right of `charge_ibp_s` have integrable sum `K + O`
  have hsum : (∫ x, (K T u (f + g) (f + g) x + O T B Z (f + g) (f + g) x)) =
      (∫ x, K T u f f x) + (∫ x, K T u g g x) + ∫ x, (O T B Z f g x + O T B Z g f x) := by
    simp only [K_add, O_add]
    rw [integral_add8 (iK f f) (iK g g) (iK f g) (iK g f) (iO f f) (iO g g) (iO f g) (iO g f),
      k1, k2, o1, o2]
    ring
  rw [charge_ibp_s (f + g) T B hB u Z hT hBB hskew hdiv, ← hsum]
  set psi := f + g
  have iC : Integrable (corrS psi T hB) := by
    have := (((integrable_finsetSum Finset.univ fun e _ =>
      (integrable_finsetSum Finset.univ fun d _ => rp_int_c d psi (cop (Aop T d e) (dpart e psi))).sub
        ((rp_int_c e psi (dpart e psi)).const_mul 16)).const_mul (-1 / 16)).add
      ((integrable_finsetSum Finset.univ fun d _ =>
        rp_int_c d psi (cop (Complex.I • (1 : V →L[ℂ] V)) (Gd psi T hB d))).const_mul
          (-1 / (8 * Real.sqrt 2))))
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    have hC : rp (psi x) (Complex.I • ∑ d : ι, (x d : ℂ) • Gd psi T hB d x) =
        ∑ d, x d * rp (psi x) (cop (Complex.I • (1 : V →L[ℂ] V)) (Gd psi T hB d) x) := by
      rw [Finset.smul_sum, rp, inner_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Complex.coe_smul, smul_comm]
      exact rp_smul_right _ _ _
    change _ = (-1 / 16 : ℝ) * ∑ e : ι, rp (psi x) (Bt T x e (dpart e psi x)) +
      (-1 / (8 * Real.sqrt 2) : ℝ) * rp (psi x) (Complex.I • ∑ d : ι, (x d : ℂ) • Gd psi T hB d x)
    simp only [Pi.add_apply, Pi.sub_apply, hC, Bt_rp, cop_apply]
  have iL : Integrable fun x : E => ‖x‖ ^ 2 * ((1 / 2 : ℝ) * ∑ d : ι, ‖dpart d psi x‖ ^ 2 +
      u x * ‖psi x‖ ^ 2 + RCLike.re ⟪psi x, ((1 / Real.sqrt 2 : ℝ) : ℂ) • Z x (psi x)⟫_ℂ) :=
    (((iK psi psi).add (iO psi psi)).sub iC).congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, Pi.add_apply, ← integrand_eq T B hB u Z psi x, add_sub_cancel_right])
  rw [← integral_add iL iC]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => integrand_eq T B hB u Z psi x)

end

#print axioms charge_parity

end FCP.ReducedTrial
