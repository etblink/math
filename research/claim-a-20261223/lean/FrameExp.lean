import FrameChange
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! LOCAL CANDIDATE, not qualified. Rotating the frame of a finite-dimensional module of the rotation generators.

`S(t)` rotates the axis `e_o` towards a unit vector `q ⊥ e_o`, so that `S(t)ᵀ e_o = cos t e_o + sin t q`. For generators `J` in a Banach algebra
with the rotation relations, `Σ S_ci S_dj J_ij = exp(-itK) J_cd exp(itK)` with `K = Σ q_b J_ob`. One ordinary differential equation; no
representation theory. -/
set_option autoImplicit false

namespace FCP.FrameExp
noncomputable section
open Matrix NormedSpace OAI.BFSSGamma FCP.RotationMultiplier FCP.WeightRestriction FCP.FrameChange

/-- `Σ v_i w_j J_ij`. -/
def pairJ {A : Type*} [AddCommGroup A] [Module ℂ A] (J : Space → Space → A) (v w : Space → ℝ) : A := ∑ i, ∑ j, ((v i * w j : ℝ) : ℂ) • J i j

section Pair
variable {A : Type*} [Ring A] [Algebra ℂ A] {J : Space → Space → A}

theorem pairJ_add_left (v v' w : Space → ℝ) : pairJ J (v + v') w = pairJ J v w + pairJ J v' w := by
  simp only [pairJ, Pi.add_apply, add_mul, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
theorem pairJ_add_right (v w w' : Space → ℝ) : pairJ J v (w + w') = pairJ J v w + pairJ J v w' := by
  simp only [pairJ, Pi.add_apply, mul_add, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
theorem pairJ_smul_left (r : ℝ) (v w : Space → ℝ) : pairJ J (r • v) w = (r : ℂ) • pairJ J v w := by
  simp only [pairJ, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, ← Complex.ofReal_mul, mul_assoc]
theorem pairJ_smul_right (r : ℝ) (v w : Space → ℝ) : pairJ J v (r • w) = (r : ℂ) • pairJ J v w := by
  simp only [pairJ, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_left_comm]
theorem pairJ_anti (hJ : ∀ a b, J b a = -J a b) (v w : Space → ℝ) : pairJ J w v = -pairJ J v w := by
  unfold pairJ
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hJ i j, smul_neg, mul_comm]

/-- `Σ_d w_d J_ad`. -/
def rowJ (J : Space → Space → A) (a : Space) (w : Space → ℝ) : A := ∑ d, ((w d : ℝ) : ℂ) • J a d

theorem pairJ_row (v w : Space → ℝ) : pairJ J v w = ∑ a, ((v a : ℝ) : ℂ) • rowJ J a w := by
  unfold pairJ rowJ
  simp only [Finset.smul_sum, smul_smul, Complex.ofReal_mul]

theorem row_comm {X : A} {a b : Space} (hc : ∀ c d, X * J c d - J c d * X = (-Complex.I) •
    ((if b = c then J a d else 0) - (if a = c then J b d else 0) - (if b = d then J a c else 0) + (if a = d then J b c else 0)))
    (v w : Space → ℝ) : X * pairJ J v w - pairJ J v w * X = (-Complex.I) •
      (((v b : ℝ) : ℂ) • rowJ J a w - ((v a : ℝ) : ℂ) • rowJ J b w - ((w b : ℝ) : ℂ) • rowJ J a v + ((w a : ℝ) : ℂ) • rowJ J b v) := by
  have e : X * pairJ J v w - pairJ J v w * X = (-Complex.I) • ∑ c, ∑ d, ((v c * w d : ℝ) : ℂ) •
      ((if b = c then J a d else 0) - (if a = c then J b d else 0) - (if b = d then J a c else 0) + (if a = d then J b c else 0)) := by
    unfold pairJ
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc, ← smul_sub, hc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => smul_comm _ _ _
  rw [e]
  congr 1
  have k1 : ∀ (b : Space) (y : Space → A), ∑ c, ∑ d, ((v c * w d : ℝ) : ℂ) • (if b = c then y d else 0) =
      ((v b : ℝ) : ℂ) • ∑ d, ((w d : ℝ) : ℂ) • y d := fun b y => by
    rw [Finset.sum_eq_single b (fun c _ hcb => Finset.sum_eq_zero fun d _ => by rw [ite_eq_right (Ne.symm hcb), smul_zero]) (by simp),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [ite_eq_left rfl, smul_smul, Complex.ofReal_mul]
  have k2 : ∀ (b : Space) (y : Space → A), ∑ c, ∑ d, ((v c * w d : ℝ) : ℂ) • (if b = d then y c else 0) =
      ((w b : ℝ) : ℂ) • ∑ c, ((v c : ℝ) : ℂ) • y c := fun b y => by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single b (fun d _ hdb => by rw [ite_eq_right (Ne.symm hdb), smul_zero]) (by simp), ite_eq_left rfl, smul_smul,
      Complex.ofReal_mul, mul_comm]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, k1, k2]
  rfl

/-- The rotation relations for general vectors. -/
theorem pairJ_comm (hc : ∀ a b c d, J a b * J c d - J c d * J a b = (-Complex.I) •
    ((if b = c then J a d else 0) - (if a = c then J b d else 0) - (if b = d then J a c else 0) + (if a = d then J b c else 0)))
    (p q v w : Space → ℝ) : pairJ J p q * pairJ J v w - pairJ J v w * pairJ J p q = (-Complex.I) •
      (((∑ b, q b * v b : ℝ) : ℂ) • pairJ J p w - ((∑ a, p a * v a : ℝ) : ℂ) • pairJ J q w - ((∑ b, q b * w b : ℝ) : ℂ) • pairJ J p v +
        ((∑ a, p a * w a : ℝ) : ℂ) • pairJ J q v) := by
  have e : pairJ J p q * pairJ J v w - pairJ J v w * pairJ J p q = (-Complex.I) • ∑ a, ∑ b, ((p a * q b : ℝ) : ℂ) •
      (((v b : ℝ) : ℂ) • rowJ J a w - ((v a : ℝ) : ℂ) • rowJ J b w - ((w b : ℝ) : ℂ) • rowJ J a v + ((w a : ℝ) : ℂ) • rowJ J b v) := by
    generalize hY : pairJ J v w = Y
    unfold pairJ
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hY, row_comm (hc a b) v w, smul_comm]
  rw [e]
  congr 1
  have k1 : ∀ v w : Space → ℝ, ∑ a, ∑ b, ((p a * q b : ℝ) : ℂ) • (((v b : ℝ) : ℂ) • rowJ J a w) = ((∑ b, q b * v b : ℝ) : ℂ) • pairJ J p w := fun v w => by
    rw [pairJ_row, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [smul_smul, ← Finset.sum_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 2
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have k2 : ∀ v w : Space → ℝ, ∑ a, ∑ b, ((p a * q b : ℝ) : ℂ) • (((v a : ℝ) : ℂ) • rowJ J b w) = ((∑ a, p a * v a : ℝ) : ℂ) • pairJ J q w := fun v w => by
    rw [pairJ_row, Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [smul_smul, ← Finset.sum_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 2
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, k1, k2]
end Pair

/-! ### The moving frame. -/

/-- The image of `v` under the rotation by `s` from `e_o` towards `q`. -/
def turn (o : Space) (q : Space → ℝ) (s : ℝ) (v : Space → ℝ) : Space → ℝ :=
  v + ((Real.cos s - 1) * v o - Real.sin s * ∑ b, v b * q b) • Pi.single o 1 + ((Real.cos s - 1) * (∑ b, v b * q b) + Real.sin s * v o) • q

theorem turn_zero (o : Space) (q v : Space → ℝ) : turn o q 0 v = v := by
  unfold turn; simp

theorem turn_axis (o : Space) (q : Space → ℝ) (hq : q o = 0) (s : ℝ) :
    turn o q s (Pi.single o 1) = Real.cos s • Pi.single o 1 + Real.sin s • q := by
  have h1 : ∑ b, (Pi.single o (1 : ℝ) : Space → ℝ) b * q b = 0 := by simp [Pi.single_apply, hq]
  unfold turn
  rw [h1, Pi.single_eq_same]
  funext b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem turn_o (o : Space) (q : Space → ℝ) (hq : q o = 0) (s : ℝ) (v : Space → ℝ) :
    turn o q s v o = Real.cos s * v o - Real.sin s * ∑ b, v b * q b := by
  unfold turn
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, hq]
  ring

theorem turn_q (o : Space) (q : Space → ℝ) (hq : q o = 0) (hq1 : ∑ b, q b * q b = 1) (s : ℝ) (v : Space → ℝ) :
    ∑ b, q b * turn o q s v b = Real.cos s * (∑ b, v b * q b) + Real.sin s * v o := by
  have h1 : ∑ b, q b * (Pi.single o (1 : ℝ) : Space → ℝ) b = 0 := by simp [Pi.single_apply, hq]
  have e : ∀ b, q b * turn o q s v b = v b * q b + ((Real.cos s - 1) * v o - Real.sin s * ∑ b, v b * q b) * (q b * (Pi.single o (1 : ℝ) : Space → ℝ) b) +
      ((Real.cos s - 1) * (∑ b, v b * q b) + Real.sin s * v o) * (q b * q b) := fun b => by
    unfold turn
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, hq1]
  ring

theorem turn_hasDerivAt (o : Space) (q : Space → ℝ) (hq : q o = 0) (hq1 : ∑ b, q b * q b = 1) (v : Space → ℝ) (s : ℝ) :
    HasDerivAt (fun s => turn o q s v) ((turn o q s v o) • q + (-(∑ b, q b * turn o q s v b)) • Pi.single o 1) s := by
  rw [turn_o o q hq, turn_q o q hq hq1]
  rw [hasDerivAt_pi]
  intro b
  have h1 : HasDerivAt (fun s => v b + ((Real.cos s - 1) * v o - Real.sin s * ∑ b, v b * q b) * (Pi.single o (1 : ℝ) : Space → ℝ) b +
      ((Real.cos s - 1) * (∑ b, v b * q b) + Real.sin s * v o) * q b)
      ((-Real.sin s * v o - Real.cos s * ∑ b, v b * q b) * (Pi.single o (1 : ℝ) : Space → ℝ) b +
        (-Real.sin s * (∑ b, v b * q b) + Real.cos s * v o) * q b) s := by
    have c := (Real.hasDerivAt_cos s).sub_const 1
    have d := Real.hasDerivAt_sin s
    exact ((((c.mul_const _).sub (d.mul_const _)).mul_const _).const_add (v b)).add (((c.mul_const _).add (d.mul_const _)).mul_const _)
  refine HasDerivAt.congr_deriv (f := fun s => turn o q s v b) h1 ?_
  change _ = (Real.cos s * v o - Real.sin s * ∑ b, v b * q b) * q b +
    (-(Real.cos s * (∑ b, v b * q b) + Real.sin s * v o)) * (Pi.single o (1 : ℝ) : Space → ℝ) b
  ring

section Flow
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {J : Space → Space → 𝔸}

omit [CompleteSpace 𝔸] in
theorem pairJ_hasDerivAt {v w : ℝ → Space → ℝ} {v' w' : Space → ℝ} {s : ℝ} (hv : HasDerivAt v v' s) (hw : HasDerivAt w w' s) :
    HasDerivAt (fun s => pairJ J (v s) (w s)) (pairJ J v' (w s) + pairJ J (v s) w') s := by
  have h : HasDerivAt (fun s => pairJ J (v s) (w s)) (∑ i, ∑ j, ((v' i * w s j + v s i * w' j : ℝ) : ℂ) • J i j) s := by
    unfold pairJ
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact (((hasDerivAt_pi.mp hv i).mul (hasDerivAt_pi.mp hw j)).ofReal_comp).smul_const (J i j)
  convert h using 1
  simp only [pairJ, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

/-- **Conjugation by the exponential turns the frame.** -/
theorem exp_turn (hanti : ∀ a b, J b a = -J a b) (hc : ∀ a b c d, J a b * J c d - J c d * J a b = (-Complex.I) •
    ((if b = c then J a d else 0) - (if a = c then J b d else 0) - (if b = d then J a c else 0) + (if a = d then J b c else 0)))
    (o : Space) (q : Space → ℝ) (hq : q o = 0) (hq1 : ∑ b, q b * q b = 1) (v w : Space → ℝ) (s : ℝ) :
    exp (s • (Complex.I • pairJ J (Pi.single o 1) q)) * pairJ J (turn o q s v) (turn o q s w) *
      exp (-(s • (Complex.I • pairJ J (Pi.single o 1) q))) = pairJ J v w := by
  set K := pairJ J (Pi.single o 1) q with hK
  set X := Complex.I • K with hX
  let F : ℝ → 𝔸 := fun s => pairJ J (turn o q s v) (turn o q s w)
  have hF : ∀ s, HasDerivAt F (F s * X - X * F s) s := fun s => by
    have h1 := pairJ_hasDerivAt (J := J) (turn_hasDerivAt o q hq hq1 v s) (turn_hasDerivAt o q hq hq1 w s)
    convert h1 using 1
    have h2 := pairJ_comm hc (Pi.single o 1) q (turn o q s v) (turn o q s w)
    have h3 : ∀ y : Space → ℝ, ∑ a, (Pi.single o (1 : ℝ) : Space → ℝ) a * y a = y o := fun y => by simp [Pi.single_apply]
    rw [h3, h3, ← hK] at h2
    have h4 : F s * X - X * F s = (-Complex.I) • (K * F s - F s * K) := by
      rw [hX, mul_smul_comm, smul_mul_assoc, ← smul_sub, neg_smul, ← smul_neg, neg_sub]
    rw [h4, h2, smul_smul, neg_mul_neg, Complex.I_mul_I]
    simp only [pairJ_add_left, pairJ_add_right, pairJ_smul_left, pairJ_smul_right]
    rw [pairJ_anti hanti (turn o q s v) q, pairJ_anti hanti (turn o q s v) (Pi.single o 1)]
    push_cast
    module
  let φ : ℝ → 𝔸 := fun s => exp (s • X) * F s * exp (s • (-X))
  have hφ : ∀ s, HasDerivAt φ 0 s := fun s => by
    have h := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X s).mul (hF s)).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) s)
    convert h using 1
    change 0 = _ + exp (s • X) * F s * _
    noncomm_ring
  have hc' := is_const_of_deriv_eq_zero (fun s => (hφ s).differentiableAt) (fun s => (hφ s).deriv) s 0
  have h0 : φ 0 = pairJ J v w := by
    change exp ((0 : ℝ) • X) * pairJ J (turn o q 0 v) (turn o q 0 w) * exp ((0 : ℝ) • (-X)) = _
    rw [zero_smul, zero_smul, exp_zero, one_mul, mul_one, turn_zero, turn_zero]
  rw [← smul_neg]
  exact hc'.trans h0

/-- The same, without naming the exponential. -/
theorem exists_turn (hanti : ∀ a b, J b a = -J a b) (hc : ∀ a b c d, J a b * J c d - J c d * J a b = (-Complex.I) •
    ((if b = c then J a d else 0) - (if a = c then J b d else 0) - (if b = d then J a c else 0) + (if a = d then J b c else 0)))
    (o : Space) (q : Space → ℝ) (hq : q o = 0) (hq1 : ∑ b, q b * q b = 1) (s : ℝ) :
    ∃ U V : 𝔸, U * V = 1 ∧ V * U = 1 ∧ ∀ v w, pairJ J (turn o q s v) (turn o q s w) * V = V * pairJ J v w := by
  let Z := s • (Complex.I • pairJ J (Pi.single o 1) q)
  have : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have e1 : exp Z * exp (-Z) = 1 := by rw [← exp_add_of_commute (Commute.neg_right (Commute.refl Z)), add_neg_cancel, exp_zero]
  have e2 : exp (-Z) * exp Z = 1 := by rw [← exp_add_of_commute (Commute.neg_left (Commute.refl Z)), neg_add_cancel, exp_zero]
  refine ⟨exp Z, exp (-Z), e1, e2, fun v w => ?_⟩
  have h : exp Z * pairJ J (turn o q s v) (turn o q s w) * exp (-Z) = pairJ J v w := exp_turn hanti hc o q hq hq1 v w s
  rw [← h, ← mul_assoc, ← mul_assoc, e2, one_mul]

#print axioms exp_turn
#print axioms exists_turn
end Flow
end
end FCP.FrameExp
