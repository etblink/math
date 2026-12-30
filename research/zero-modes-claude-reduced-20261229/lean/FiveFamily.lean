import RadialGram

/-! The five-family identity for a two-parity scalar-profile trial, abstract form.

Trial: `ψ = F • Σ_i a_i s^{k_i} p_i + G • Σ_j b_j s^{l_j} q_j`, with `F, G` even real Schwartz
profiles, `p_i` homogeneous of even degree, `q_j` homogeneous of odd degree. Then
(`five_family`) the weighted charge energy is a sum of three integrals whose integrands contain
only the Gram functions

* `M, τ, β` between sections of equal parity, and
* `y, v` between sections of opposite parity.

No `t` or `ν` contraction and no cross-parity mass, `τ` or `β` contraction occurs. The mass
(`five_family_mass`) uses `M` alone. -/

set_option linter.unusedSectionVars false

namespace FCP.ReducedTrial

open MeasureTheory SchwartzMap
open FCP.BFSSFixed52ChargeIBP FCP.BFSSFixed52ChargeIBPWeighted FCP.BFSSFixed52ChargeIBPWeightS
open scoped InnerProductSpace LineDeriv

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

local notation "E" => EuclideanSpace ℝ ι

variable {S : Type*} [Fintype S] (T : S → ι → V →L[ℂ] V)
variable {J J' : Type*} [Fintype J] [Fintype J']

/-- Same-parity block density: profile `F`, coefficients `c`, radial powers `k`, degrees `n`. -/
def blockD (u : E → ℝ) (F : 𝓢(E, ℝ)) (c : J → ℝ) (k n : J → ℕ) (M τ β : J → J → E → ℝ) (x : E) : ℝ :=
  F x ^ 2 * (∑ i, ∑ j, c i * c j * ((‖x‖ ^ 2) ^ (k i + k j) *
      ((1 / 2) * ‖x‖ ^ 2 * τ i j x +
        (2 * k i * k j + k i * n j + k j * n i + ‖x‖ ^ 2 * u x) * M i j x - (1 / 16) * β i j x))) -
    (1 / 2) * ((∑ i, ∑ j, c i * c j * ((‖x‖ ^ 2) ^ (k i + k j) * M i j x)) * lap F x)

/-- Mass density of a block. -/
def massD (F : 𝓢(E, ℝ)) (c : J → ℝ) (k : J → ℕ) (M : J → J → E → ℝ) (x : E) : ℝ :=
  F x ^ 2 * ∑ i, ∑ j, c i * c j * ((‖x‖ ^ 2) ^ (k i + k j) * M i j x)

/-- Opposite-parity density; `y`, `v` are the two-sided contractions. -/
def crossD (F G : 𝓢(E, ℝ)) (c : J → ℝ) (k : J → ℕ) (c' : J' → ℝ) (k' : J' → ℕ)
    (y v : J → J' → E → ℝ) (x : E) : ℝ :=
  F x * G x * ∑ i, ∑ j, c i * c' j * ((‖x‖ ^ 2) ^ (k i + k' j) *
    (‖x‖ ^ 2 * y i j x - (1 / 8) * v i j x))

/-- Homogeneous of degree `n`. -/
def Hom (n : ℕ) (p : E → V) : Prop := ∀ (t : ℝ) (x : E), p (t • x) = t ^ n • p x

theorem comb_par (c : J → ℝ) (k n : J → ℕ) {p : J → E → V} (hh : ∀ j, Hom (n j) (p j)) {σ : ℝ}
    (hn : ∀ j, (-1 : ℝ) ^ n j = σ) (x : E) : comb c k p (-x) = σ • comb c k p x := by
  simp only [comb, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hh j (-1) x
  rw [neg_one_smul, hn] at h
  rw [rad, rad, norm_neg, h, smul_comm _ σ, smul_comm _ σ]

theorem fp_par (F : 𝓢(E, ℝ)) (hF : ∀ x, F (-x) = F x) {P : E → V} (hP : P.HasTemperateGrowth)
    {σ : ℝ} (h : ∀ x, P (-x) = σ • P x) : Par σ (fp F hP) := fun x => by
  rw [fp_apply, fp_apply, hF, h, smul_comm]

/-- The two-parity scalar-profile trial. -/
def trial2 (F G : 𝓢(E, ℝ)) (c : J → ℝ) (k : J → ℕ) {p : J → E → V}
    (hp : ∀ j, (p j).HasTemperateGrowth) (c' : J' → ℝ) (k' : J' → ℕ) {q : J' → E → V}
    (hq : ∀ j, (q j).HasTemperateGrowth) : 𝓢(E, V) :=
  fp F (comb_growth c k hp) + fp G (comb_growth c' k' hq)

theorem trial2_apply (F G : 𝓢(E, ℝ)) (c : J → ℝ) (k : J → ℕ) {p : J → E → V}
    (hp : ∀ j, (p j).HasTemperateGrowth) (c' : J' → ℝ) (k' : J' → ℕ) {q : J' → E → V}
    (hq : ∀ j, (q j).HasTemperateGrowth) (x : E) :
    trial2 F G c k hp c' k' hq x = F x • (∑ j, (c j * (‖x‖ ^ 2) ^ k j) • p j x) +
      G x • ∑ j, (c' j * (‖x‖ ^ 2) ^ k' j) • q j x := by
  rw [trial2, add_apply, fp_apply, fp_apply]
  simp only [comb, rad, smul_smul]

/-- **Five-family identity.** -/
theorem five_family (B : S → E → V →L[ℂ] V) (hB : ∀ α, (B α).HasTemperateGrowth)
    (hBe : ∀ α x, B α (-x) = B α x) (u : E → ℝ) (hu : ∀ x, u (-x) = u x)
    (Z : E → V →L[ℂ] V) (hZ : ∀ x, Z (-x) = -Z x)
    (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (hBB : ∀ x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L B α x = ((16 * u x : ℝ) : ℂ) • 1)
    (hskew : ∀ d x, ∑ α, ContinuousLinearMap.adjoint (B α x) ∘L T α d =
      -∑ α, ContinuousLinearMap.adjoint (T α d) ∘L B α x)
    (hdiv : ∀ x, ∑ d, ∑ α, ContinuousLinearMap.adjoint (T α d) ∘L fderiv ℝ (B α) x (ed d) =
      (16 * Complex.I) • Z x)
    (F G : 𝓢(E, ℝ)) (hF : ∀ x, F (-x) = F x) (hG : ∀ x, G (-x) = G x)
    (c : J → ℝ) (k n : J → ℕ) {p : J → E → V} (hp : ∀ j, (p j).HasTemperateGrowth)
    (hph : ∀ j, Hom (n j) (p j)) (hn : ∀ j, (-1 : ℝ) ^ n j = 1)
    (c' : J' → ℝ) (k' n' : J' → ℕ) {q : J' → E → V} (hq : ∀ j, (q j).HasTemperateGrowth)
    (hqh : ∀ j, Hom (n' j) (q j)) (hn' : ∀ j, (-1 : ℝ) ^ n' j = -1) :
    (1 / 16 : ℝ) * ∑ α, ∫ x : E, ‖x‖ ^ 2 *
        ‖(-Complex.I / (Real.sqrt 2 : ℂ)) • ∑ d : ι, T α d (dpart d (trial2 F G c k hp c' k' hq) x) +
          B α x (trial2 F G c k hp c' k' hq x)‖ ^ 2 =
      (∫ x, blockD u F c k n (fun i j => gM (p i) (p j)) (fun i j => gT (p i) (p j))
          (fun i j => gB T (p i) (p j)) x) +
        (∫ x, blockD u G c' k' n' (fun i j => gM (q i) (q j)) (fun i j => gT (q i) (q j))
          (fun i j => gB T (q i) (q j)) x) +
        ∫ x, crossD F G c k c' k'
          (fun i j x => (1 / Real.sqrt 2) * (rp (p i x) (Z x (q j x)) + rp (q j x) (Z x (p i x))))
          (fun i j x => (1 / Real.sqrt 2) *
            (rp (p i x) (Cw T B x (q j x)) + rp (q j x) (Cw T B x (p i x)))) x := by
  have h1 := charge_parity T B hB hBe u hu Z hZ hT hBB hskew hdiv
    (fp_par F hF (comb_growth c k hp) (comb_par c k n hph hn))
    (fp_par G hG (comb_growth c' k' hq) (comb_par c' k' n' hqh hn'))
  refine h1.trans ?_
  rw [(block T B hB u hT hBB F _).2, (block T B hB u hT hBB G _).2]
  refine congrArg₂ _ (congrArg₂ _ (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
    (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  · simp only [blockD, polyK_gram T hT u c k n hp hph, nq_gram]
  · simp only [blockD, polyK_gram T hT u c' k' n' hq hqh, nq_gram]
  · have hL (L : V →L[ℂ] V) : rp (fp F (comb_growth c k hp) x) (L (fp G (comb_growth c' k' hq) x)) +
        rp (fp G (comb_growth c' k' hq) x) (L (fp F (comb_growth c k hp) x)) =
        F x * G x * ∑ i, ∑ j, c i * c' j * ((‖x‖ ^ 2) ^ (k i + k' j) *
          (rp (p i x) (L (q j x)) + rp (q j x) (L (p i x)))) := by
      have hr (r : ℝ) (w : V) : L (r • w) = r • L w := by
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
      rw [fp_apply, fp_apply, hr, hr]
      simp only [rp_smul_left, rp_smul_right, cross_gram]
      rw [Finset.sum_comm (γ := J')]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm (k' j)]
      ring
    have e : O T B Z (fp F (comb_growth c k hp)) (fp G (comb_growth c' k' hq)) x +
        O T B Z (fp G (comb_growth c' k' hq)) (fp F (comb_growth c k hp)) x =
        (1 / Real.sqrt 2) * (‖x‖ ^ 2 *
          (rp (fp F (comb_growth c k hp) x) (Z x (fp G (comb_growth c' k' hq) x)) +
            rp (fp G (comb_growth c' k' hq) x) (Z x (fp F (comb_growth c k hp) x))) -
          (1 / 8) * (rp (fp F (comb_growth c k hp) x) (Cw T B x (fp G (comb_growth c' k' hq) x)) +
            rp (fp G (comb_growth c' k' hq) x) (Cw T B x (fp F (comb_growth c k hp) x)))) := by
      rw [O, O]; ring
    refine e.trans ?_
    rw [hL, hL, crossD]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The mass of the trial: same-parity `M` contractions only. -/
theorem five_family_mass (F G : 𝓢(E, ℝ)) (hF : ∀ x, F (-x) = F x) (hG : ∀ x, G (-x) = G x)
    (c : J → ℝ) (k n : J → ℕ) {p : J → E → V} (hp : ∀ j, (p j).HasTemperateGrowth)
    (hph : ∀ j, Hom (n j) (p j)) (hn : ∀ j, (-1 : ℝ) ^ n j = 1)
    (c' : J' → ℝ) (k' n' : J' → ℕ) {q : J' → E → V} (hq : ∀ j, (q j).HasTemperateGrowth)
    (hqh : ∀ j, Hom (n' j) (q j)) (hn' : ∀ j, (-1 : ℝ) ^ n' j = -1) :
    ∫ x, ‖trial2 F G c k hp c' k' hq x‖ ^ 2 =
      (∫ x, massD F c k (fun i j => gM (p i) (p j)) x) +
        ∫ x, massD G c' k' (fun i j => gM (q i) (q j)) x := by
  set f := fp F (comb_growth c k hp) with hf
  set g := fp G (comb_growth c' k' hq) with hg
  have pf := fp_par F hF (comb_growth c k hp) (comb_par c k n hph hn)
  have pg := fp_par G hG (comb_growth c' k' hq) (comb_par c' k' n' hqh hn')
  have z : (∫ x, rp (f x) (g x)) = 0 := odd_integral fun x => by
    rw [pf x, pg x, rp_smul_left, rp_smul_right]; ring
  have hs (F : 𝓢(E, ℝ)) {P : E → V} (hP : P.HasTemperateGrowth) (x : E) :
      rp (fp F hP x) (fp F hP x) = F x ^ 2 * nq P x := by
    rw [fp_apply, rp_smul_left, rp_smul_right, nq]; ring
  have e (x : E) : ‖trial2 F G c k hp c' k' hq x‖ ^ 2 =
      massD F c k (fun i j => gM (p i) (p j)) x + massD G c' k' (fun i j => gM (q i) (q j)) x +
        2 * rp (f x) (g x) := by
    rw [massD, massD, ← nq_gram, ← nq_gram, ← hs F (comb_growth c k hp), ← hs G (comb_growth c' k' hq),
      ← rp_self]
    change rp (f x + g x) (f x + g x) = rp (f x) (f x) + rp (g x) (g x) + _
    rw [rp_add_left, rp_add_right, rp_add_right, rp_comm (g x) (f x)]
    ring
  have i1 : Integrable (massD F c k (fun i j => gM (p i) (p j))) :=
    (rp_int f f).congr (Filter.Eventually.of_forall fun x => by
      simp only [massD, ← nq_gram]; exact hs F _ x)
  have i2 : Integrable (massD G c' k' (fun i j => gM (q i) (q j))) :=
    (rp_int g g).congr (Filter.Eventually.of_forall fun x => by
      simp only [massD, ← nq_gram]; exact hs G _ x)
  simp only [e]
  rw [integral_add (f := fun x => massD F c k (fun i j => gM (p i) (p j)) x +
      massD G c' k' (fun i j => gM (q i) (q j)) x) (i1.add i2) ((rp_int f g).const_mul 2),
    integral_add i1 i2, integral_const_mul, z]
  ring

end

#print axioms five_family
#print axioms five_family_mass

end FCP.ReducedTrial
