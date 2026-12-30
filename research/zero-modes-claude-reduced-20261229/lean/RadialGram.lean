import ScalarBlock

/-! Radial powers: the block identity in terms of the Gram functions of homogeneous sections.

A block polynomial is `P = Σ_j c_j s^{k_j} p_j`, `s = ‖x‖²`, with `p_j` homogeneous of degree `d_j`.
The radial powers are carried by exact scalar factors, so only the Gram functions of the `p_j`
themselves are needed:

* `Σ_e Re⟪∂_e(s^k p_i), ∂_e(s^h p_j)⟫ = s^{k+h} τ_ij + (4kh + 2k d_j + 2h d_i) s^{k+h−1} M_ij`
  (Euler's identity; stated multiplied by `s/2`), and
* `Σ_e Re⟪s^k p_i, B_e ∂_e(s^h p_j)⟫ = s^{k+h} β_ij`, since `Σ_e x_e B_e(x) = 0`.

`polyK_gram`, `nq_gram` and `cross_gram` give the five families `M, τ, β, y, v`. -/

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

theorem rp_sum_left {κ : Type*} (s : Finset κ) (f : κ → V) (b : V) :
    rp (∑ i ∈ s, f i) b = ∑ i ∈ s, rp (f i) b := by rw [rp, sum_inner, map_sum]; rfl
theorem rp_sum_right {κ : Type*} (s : Finset κ) (f : κ → V) (b : V) :
    rp b (∑ i ∈ s, f i) = ∑ i ∈ s, rp b (f i) := by rw [rp, inner_sum, map_sum]; rfl

theorem sum_sq (x : E) : ∑ e : ι, x e * x e = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun e _ => by rw [Real.norm_eq_abs, sq_abs, sq]

/-- `Σ_e x_e B_e(x) = 0`, weakly. -/
theorem Bt_radial (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (x : E) (p q : V) : ∑ e : ι, x e * rp p (Bt T x e q) = 0 := by
  set a : ι → ι → ℝ := fun d e => rp p (Aop T d e q) with ha
  have h (d e : ι) : a d e + a e d = if d = e then 32 * rp p q else 0 := by
    have h2 := congrArg (fun A : V →L[ℂ] V => rp p (A q)) (hT d e)
    simp only [add_apply, rp_add_right] at h2
    refine h2.trans ?_
    by_cases h : d = e
    · simp only [ite_eq_left h]
      have : ((32 : ℂ) • (1 : V →L[ℂ] V)) q = (32 : ℝ) • q := by
        rw [← Complex.coe_smul]; norm_num
      rw [this, rp_smul_right]
    · simp only [ite_eq_right h]
      simp [rp]
  have h1 : ∑ e : ι, x e * rp p (Bt T x e q) =
      (∑ e : ι, ∑ d : ι, x e * x d * a d e) - 16 * ‖x‖ ^ 2 * rp p q := by
    rw [← sum_sq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Bt_rp, mul_sub, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun d _ => by rw [ha]; ring) (by ring)
  have h2 : (∑ e : ι, ∑ d : ι, x e * x d * a d e) = ∑ e : ι, ∑ d : ι, x e * x d * a e d := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => by ring
  have h3 : (∑ e : ι, ∑ d : ι, x e * x d * a d e) + (∑ e : ι, ∑ d : ι, x e * x d * a e d) =
      32 * ‖x‖ ^ 2 * rp p q := by
    rw [← Finset.sum_add_distrib, ← sum_sq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add, h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [h1]
  linarith

/-! ### One radial section -/

/-- `s^k p`. -/
def rad (k : ℕ) (p : E → V) (x : E) : V := (‖x‖ ^ 2) ^ k • p x

theorem rad_growth (k : ℕ) {p : E → V} (hp : p.HasTemperateGrowth) :
    (rad k p).HasTemperateGrowth := (normsq_tg.pow k).smul hp

/-- `2k s^{k−1}`. -/
def ar (k : ℕ) (x : E) : ℝ := 2 * k * (‖x‖ ^ 2) ^ (k - 1)

theorem s_ar (k : ℕ) (x : E) : ‖x‖ ^ 2 * ar k x = 2 * k * (‖x‖ ^ 2) ^ k := by
  cases k with
  | zero => simp [ar]
  | succ k => rw [ar, Nat.add_sub_cancel, pow_succ]; ring

theorem dP_rad (k : ℕ) {p : E → V} (hp : p.HasTemperateGrowth) (e : ι) (x : E) :
    dP (rad k p) e x = (ar k x * x e) • p x + (‖x‖ ^ 2) ^ k • dP p e x := by
  have h1 : HasFDerivAt p (fderiv ℝ p x) x :=
    (hp.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (fderiv ℝ (fun y : E => ‖y‖ ^ 2) x) x :=
    (normsq_tg.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h3 := dW_normsq e x
  rw [dW] at h3
  have h0 : HasFDerivAt (rad k p) _ x := (h2.pow k).fun_smul h1
  rw [dP, h0.fderiv]
  change (‖x‖ ^ 2) ^ k • fderiv ℝ p x (ed e) +
    ((k • (‖x‖ ^ 2) ^ (k - 1)) * fderiv ℝ (fun y : E => ‖y‖ ^ 2) x (ed e)) • p x = _
  rw [h3, add_comm]
  refine congrArg₂ _ (congrArg (· • p x) ?_) rfl
  simp only [ar, nsmul_eq_mul]
  ring

/-- Euler's identity for a homogeneous field. -/
theorem euler {p : E → V} (hp : p.HasTemperateGrowth) {n : ℕ}
    (hh : ∀ (t : ℝ) (x : E), p (t • x) = t ^ n • p x) (x : E) :
    ∑ e : ι, x e • dP p e x = (n : ℝ) • p x := by
  have h1 : HasFDerivAt p (fderiv ℝ p x) x :=
    (hp.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hx : x = ∑ e : ι, x e • (ed e : E) := by
    ext i
    simp [ed, Pi.single_apply]
  have hl : ∑ e : ι, x e • dP p e x = fderiv ℝ p x x := by
    conv_rhs => rw [hx, map_sum]
    simp only [map_smul]
    rw [← hx]; rfl
  rw [hl]
  have hc : HasDerivAt (fun t : ℝ => t • x) x 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1' : HasFDerivAt p (fderiv ℝ p x) ((1 : ℝ) • x) := by rwa [one_smul]
  have h2 : HasDerivAt (fun t : ℝ => p (t • x)) (fderiv ℝ p x x) 1 := h1'.comp_hasDerivAt 1 hc
  have h3 : HasDerivAt (fun t : ℝ => p (t • x)) ((n : ℝ) • p x) 1 := by
    have := (hasDerivAt_pow n (1 : ℝ)).smul_const (p x)
    simp only [one_pow, mul_one] at this
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hh t x)
  exact h2.unique h3

/-! ### Gram functions -/

/-- Mass. -/
def gM (p q : E → V) (x : E) : ℝ := rp (p x) (q x)
/-- `τ`: derivative against derivative. -/
def gT (p q : E → V) (x : E) : ℝ := ∑ e : ι, rp (dP p e x) (dP q e x)
/-- `β`: field against the first-order weight correction of the derivative. -/
def gB (p q : E → V) (x : E) : ℝ := ∑ e : ι, rp (p x) (Bt T x e (dP q e x))

theorem gM_rad (k h : ℕ) (p q : E → V) (x : E) :
    gM (rad k p) (rad h q) x = (‖x‖ ^ 2) ^ (k + h) * gM p q x := by
  simp only [gM, rad, rp_smul_left, rp_smul_right, pow_add]
  ring

theorem gT_rad (k h : ℕ) {p q : E → V} (hp : p.HasTemperateGrowth) (hq : q.HasTemperateGrowth)
    {m n : ℕ} (hp' : ∀ (t : ℝ) (x : E), p (t • x) = t ^ m • p x)
    (hq' : ∀ (t : ℝ) (x : E), q (t • x) = t ^ n • q x) (x : E) :
    ‖x‖ ^ 2 * ((1 / 2) * gT (rad k p) (rad h q) x) = (‖x‖ ^ 2) ^ (k + h) *
      ((1 / 2) * ‖x‖ ^ 2 * gT p q x + (2 * k * h + k * n + h * m) * gM p q x) := by
  have e1 : ∑ e : ι, x e * rp (p x) (dP q e x) = n * gM p q x := by
    have := congrArg (rp (p x)) (euler hq hq' x)
    simpa only [rp_sum_right, rp_smul_right, gM] using this
  have e2 : ∑ e : ι, x e * rp (dP p e x) (q x) = m * gM p q x := by
    have := congrArg (fun w => rp w (q x)) (euler hp hp' x)
    simpa only [rp_sum_left, rp_smul_left, gM] using this
  have h0 : gT (rad k p) (rad h q) x = ar k x * ar h x * gM p q x * ∑ e : ι, x e * x e +
      ar k x * (‖x‖ ^ 2) ^ h * ∑ e : ι, x e * rp (p x) (dP q e x) +
      ar h x * (‖x‖ ^ 2) ^ k * ∑ e : ι, x e * rp (dP p e x) (q x) +
      (‖x‖ ^ 2) ^ k * (‖x‖ ^ 2) ^ h * gT p q x := by
    simp only [gT, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [dP_rad k hp, dP_rad h hq]
    simp only [rp_add_left, rp_add_right, rp_smul_left, rp_smul_right, gM]
    ring
  rw [h0, e1, e2, sum_sq, pow_add]
  have a1 := s_ar k x
  have a2 := s_ar h x
  linear_combination ((1 / 2) * ‖x‖ ^ 2 * ar h x * gM p q x +
    (1 / 2) * (‖x‖ ^ 2) ^ h * n * gM p q x) * a1 +
    (k * (‖x‖ ^ 2) ^ k * gM p q x + (1 / 2) * (‖x‖ ^ 2) ^ k * m * gM p q x) * a2

theorem gB_rad (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (k h : ℕ) (p : E → V) {q : E → V} (hq : q.HasTemperateGrowth) (x : E) :
    gB T (rad k p) (rad h q) x = (‖x‖ ^ 2) ^ (k + h) * gB T p q x := by
  have h0 : gB T (rad k p) (rad h q) x = (‖x‖ ^ 2) ^ k * ar h x * ∑ e : ι, x e * rp (p x) (Bt T x e (q x)) +
      (‖x‖ ^ 2) ^ k * (‖x‖ ^ 2) ^ h * gB T p q x := by
    simp only [gB, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [dP_rad h hq, map_add, ← Complex.coe_smul (ar h x * x e), ← Complex.coe_smul (_ ^ h) (dP q e x),
      map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
    simp only [rad, rp_add_right, rp_smul_left, rp_smul_right]
    ring
  rw [h0, Bt_radial T hT, pow_add]
  ring

/-! ### Finite combinations -/

variable {J J' : Type*} [Fintype J] [Fintype J']

/-- `Σ_j c_j s^{k_j} p_j`. -/
def comb (c : J → ℝ) (k : J → ℕ) (p : J → E → V) (x : E) : V := ∑ j, c j • rad (k j) (p j) x

theorem comb_growth (c : J → ℝ) (k : J → ℕ) {p : J → E → V} (hp : ∀ j, (p j).HasTemperateGrowth) :
    (comb c k p).HasTemperateGrowth :=
  Function.HasTemperateGrowth.sum fun j _ =>
    (Function.HasTemperateGrowth.const (c j)).smul (rad_growth (k j) (hp j))

theorem dP_comb (c : J → ℝ) (k : J → ℕ) {p : J → E → V} (hp : ∀ j, (p j).HasTemperateGrowth)
    (e : ι) (x : E) : dP (comb c k p) e x = ∑ j, c j • dP (rad (k j) (p j)) e x := by
  have h (j : J) : HasFDerivAt (rad (k j) (p j)) (fderiv ℝ (rad (k j) (p j)) x) x :=
    ((rad_growth (k j) (hp j)).1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h0 : HasFDerivAt (comb c k p) (∑ j, c j • fderiv ℝ (rad (k j) (p j)) x) x :=
    HasFDerivAt.fun_sum fun j _ => (h j).fun_const_smul (c j)
  rw [dP, h0.fderiv, sum_apply]
  rfl

theorem comb_bil (L : V →L[ℂ] V) (c : J → ℝ) (c' : J' → ℝ) (f : J → V) (g : J' → V) :
    rp (∑ i, c i • f i) (L (∑ j, c' j • g j)) = ∑ i, ∑ j, c i * c' j * rp (f i) (L (g j)) := by
  rw [rp_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, rp_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.coe_smul (c' j), map_smul, Complex.coe_smul, rp_smul_left, rp_smul_right]
  ring

theorem sum_comm3 (a : J → J → ι → ℝ) :
    ∑ i, ∑ j, ∑ e, a i j e = ∑ e, ∑ i, ∑ j, a i j e := by
  rw [Finset.sum_comm]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_comm

/-- Mass of a block. -/
theorem nq_gram (c : J → ℝ) (k : J → ℕ) (p : J → E → V) (x : E) :
    nq (comb c k p) x = ∑ i, ∑ j, c i * c j * ((‖x‖ ^ 2) ^ (k i + k j) * gM (p i) (p j) x) := by
  have h := comb_bil (1 : V →L[ℂ] V) c c (fun i => rad (k i) (p i) x) (fun i => rad (k i) (p i) x)
  refine h.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [← gM_rad]; rfl

/-- **Polynomial part of a block** in the mass, `τ` and `β` Gram functions. -/
theorem polyK_gram (hT : ∀ d e, Aop T d e + Aop T e d = if d = e then (32 : ℂ) • 1 else 0)
    (u : E → ℝ) (c : J → ℝ) (k n : J → ℕ) {p : J → E → V} (hp : ∀ j, (p j).HasTemperateGrowth)
    (hh : ∀ j (t : ℝ) (x : E), p j (t • x) = t ^ n j • p j x) (x : E) :
    polyK T u (comb c k p) x = ∑ i, ∑ j, c i * c j * ((‖x‖ ^ 2) ^ (k i + k j) *
      ((1 / 2) * ‖x‖ ^ 2 * gT (p i) (p j) x +
        (2 * k i * k j + k i * n j + k j * n i + ‖x‖ ^ 2 * u x) * gM (p i) (p j) x -
        (1 / 16) * gB T (p i) (p j) x)) := by
  have h1 : ∑ e : ι, rp (dP (comb c k p) e x) (dP (comb c k p) e x) =
      ∑ i, ∑ j, c i * c j * gT (rad (k i) (p i)) (rad (k j) (p j)) x := by
    simp only [gT, Finset.mul_sum]
    rw [sum_comm3]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [dP_comb c k hp]
    exact comb_bil (1 : V →L[ℂ] V) c c _ _
  have h2 : ∑ e : ι, rp (comb c k p x) (Bt T x e (dP (comb c k p) e x)) =
      ∑ i, ∑ j, c i * c j * gB T (rad (k i) (p i)) (rad (k j) (p j)) x := by
    simp only [gB, Finset.mul_sum]
    rw [sum_comm3]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [dP_comb c k hp]
    exact comb_bil (Bt T x e) c c _ _
  rw [polyK, h1, h2, nq_gram]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have a1 := gT_rad (k i) (k j) (hp i) (hp j) (hh i) (hh j) x
  have a2 := gB_rad T hT (k i) (k j) (p i) (hp j) x
  rw [a2]
  linear_combination c i * c j * a1

/-- An operator family `L(x)` between two blocks (used for `y` and `v`). -/
theorem cross_gram (L : V →L[ℂ] V) (c : J → ℝ) (k : J → ℕ) (p : J → E → V)
    (c' : J' → ℝ) (k' : J' → ℕ) (p' : J' → E → V) (x : E) :
    rp (comb c k p x) (L (comb c' k' p' x)) =
      ∑ i, ∑ j, c i * c' j * ((‖x‖ ^ 2) ^ (k i + k' j) * rp (p i x) (L (p' j x))) := by
  refine (comb_bil L c c' _ _).trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [rad, rad, ← Complex.coe_smul (_ ^ k' j), map_smul, Complex.coe_smul, rp_smul_left,
    rp_smul_right, pow_add]
  ring

end

#print axioms polyK_gram
#print axioms cross_gram

end FCP.ReducedTrial
