import RankSplit

/-! LOCAL CANDIDATE, not qualified. **The partition of the charge index into ranks `6, 2, 6, 2` at a configuration `X`.**

`Q e = (P₀, J, P₁ − J, P₂)`, `J` the projection onto two orthonormal vectors `e` of the rank-eight group. `e` is chosen for each `X` so that the six functionals of `RankSplit.exists_pair` vanish; nothing is claimed about its dependence on `X`.
`Q_sq` and `Y_split` are the two square sums that the Cauchy–Schwarz step needs. -/
set_option autoImplicit false

namespace FCP.RankSplit
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A Finset FCP.GroupedPairing FCP.ChargeProjectors
open FCP.BFSSP3AuxHardyG2OriginalPlaneCoefficientTrace FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic

/-! ### The partition. -/

/-- A vector on the first eight labels, extended by zero. -/
def ext (e : Fin 8 → ℝ) (a : Fin 16) : ℝ := if h : a.val < 8 then e ⟨a.val, h⟩ else 0

theorem ext_em (e : Fin 8 → ℝ) (a : Fin 8) : ext e (em a) = e a := by
  unfold ext em; rw [dite_eq_left (by simp)]; rfl

theorem ext_sum (e : Fin 8 → ℝ) (f : Fin 16 → ℝ) : ∑ a, ext e a * f a = ∑ a, e a * f (em a) := by
  have h : ∑ a : Fin 16, ext e a * f a = ∑ a : Fin (8 + 8), ext e a * f a := rfl
  rw [h, Fin.sum_univ_add]
  have h1 : ∀ a : Fin 8, ext e (Fin.natAdd 8 a) = 0 := fun a => by unfold ext; rw [dite_eq_right (by simp)]
  simp_rw [h1, zero_mul]
  rw [sum_const_zero, add_zero]
  exact sum_congr rfl fun a _ => by rw [show (Fin.castAdd 8 a : Fin 16) = em a from rfl, ext_em]

theorem P1_entry (a b : Fin 16) : P 1 a b = if a = b ∧ a.val < 8 then 1 else 0 := by
  unfold P n; split_ifs <;> norm_num

theorem P1_ext (e : Fin 8 → ℝ) (a : Fin 16) : ∑ b, P 1 a b * ext e b = ext e a := by
  simp_rw [P1_entry]
  rw [sum_eq_single a (fun b _ h => by rw [ite_eq_right fun h' => h h'.1.symm, zero_mul]) (fun h => absurd (mem_univ _) h)]
  by_cases h : a.val < 8
  · rw [ite_eq_left ⟨rfl, h⟩, one_mul]
  · rw [ite_eq_right fun h' => h h'.2, zero_mul]; unfold ext; rw [dite_eq_right h]

/-- The projection onto two vectors. -/
def Jm (e : Fin 2 → Fin 8 → ℝ) : Matrix (Fin 16) (Fin 16) ℝ := fun a b => ∑ i, ext (e i) a * ext (e i) b

section Split
variable {e : Fin 2 → Fin 8 → ℝ} (he : ∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0)

theorem Jm_symm : (Jm e).transpose = Jm e := by
  ext a b
  change ∑ i, ext (e i) b * ext (e i) a = ∑ i, ext (e i) a * ext (e i) b
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem P1_Jm : P 1 * Jm e = Jm e := by
  ext a b
  rw [Matrix.mul_apply]; unfold Jm
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_mul, P1_ext]

theorem Jm_P1 : Jm e * P 1 = Jm e := by
  have h := congrArg Matrix.transpose (P1_Jm (e := e))
  rwa [Matrix.transpose_mul, Jm_symm, P_symm] at h

include he
theorem Jm_idem : Jm e * Jm e = Jm e := by
  ext a b
  rw [Matrix.mul_apply]; unfold Jm
  have h : ∀ r, (∑ i, ext (e i) a * ext (e i) r) * ∑ j, ext (e j) r * ext (e j) b = ∑ i, ∑ j, ext (e i) a * ext (e j) b * (ext (e i) r * ext (e j) r) := fun r => by
    rw [sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  have k : ∀ j, ∑ r, ext (e i) a * ext (e j) b * (ext (e i) r * ext (e j) r) = if i = j then ext (e i) a * ext (e j) b else 0 := fun j => by
    rw [← mul_sum, ext_sum]
    simp_rw [ext_em]
    rw [he]; split_ifs <;> simp
  simp_rw [k]; simp

/-- **The partition into ranks `6, 2, 6, 2`.** -/
def Q (e : Fin 2 → Fin 8 → ℝ) : Fin 4 → Matrix SpinIndex SpinIndex ℝ := ![P 0, Jm e, P 1 - Jm e, P 2]

omit he in
theorem Q_symm (g : Fin 4) : (Q e g).transpose = Q e g := by
  fin_cases g
  · exact P_symm 0
  · exact Jm_symm
  · change (P 1 - Jm e).transpose = P 1 - Jm e; rw [Matrix.transpose_sub, P_symm, Jm_symm]
  · exact P_symm 2

theorem Q_idem (g : Fin 4) : Q e g * Q e g = Q e g := by
  fin_cases g
  · exact P_idem 0
  · exact Jm_idem he
  · change (P 1 - Jm e) * (P 1 - Jm e) = P 1 - Jm e
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, P_idem, P1_Jm, Jm_P1, Jm_idem he, sub_self, sub_zero]
  · exact P_idem 2

omit he in
theorem Q_sum : ∑ g, Q e g = 1 := by
  rw [← P_sum, Fin.sum_univ_three, Fin.sum_univ_four]
  change P 0 + Jm e + (P 1 - Jm e) + P 2 = P 0 + P 1 + P 2
  abel

omit he in
/-- For a symmetric idempotent matrix, the square sum of the image is the quadratic form. -/
theorem quad {R : Matrix SpinIndex SpinIndex ℝ} (hs : R.transpose = R) (hi : R * R = R) (y : SpinIndex → ℝ) : ∑ a, (∑ b, R a b * y b) ^ 2 = ∑ b, ∑ d, y b * R b d * y d := by
  have h : ∀ a, (∑ b, R a b * y b) ^ 2 = ∑ b, ∑ d, y b * (R b a * R a d) * y d := fun a => by
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun d _ => by rw [show R b a = R a b from congrFun (congrFun hs a) b]; ring
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => by rw [← sum_mul, ← mul_sum, ← Matrix.mul_apply, hi]

theorem quad_Jm (y : SpinIndex → ℝ) : ∑ a, (∑ b, Jm e a b * y b) ^ 2 = ∑ i, (∑ a, e i a * y (em a)) ^ 2 := by
  rw [quad Jm_symm (Jm_idem he)]
  have h : ∀ i, (∑ a, e i a * y (em a)) ^ 2 = ∑ b, ∑ d, y b * (ext (e i) b * ext (e i) d) * y d := fun i => by
    rw [← ext_sum, pow_two, sum_mul_sum]; exact sum_congr rfl fun b _ => sum_congr rfl fun d _ => by ring
  simp_rw [h]
  unfold Jm
  simp_rw [mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]

/-- Pythagoras in the rank-eight group. -/
theorem quad_rest (y : SpinIndex → ℝ) : ∑ a, (∑ b, (P 1 - Jm e) a b * y b) ^ 2 = ∑ a, (∑ b, P 1 a b * y b) ^ 2 - ∑ a, (∑ b, Jm e a b * y b) ^ 2 := by
  have h := quad (Q_symm (e := e) 2) (Q_idem he 2) y
  change ∑ a, (∑ b, (P 1 - Jm e) a b * y b) ^ 2 = ∑ b, ∑ d, y b * (P 1 - Jm e) b d * y d at h
  rw [h, quad (P_symm 1) (P_idem 1), quad Jm_symm (Jm_idem he), ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by rw [Matrix.sub_apply]; ring

/-- The square sums of the partition: `6, 2, 6, 2`. -/
theorem Q_sq (g : Fin 4) : ∑ a, ∑ b, Q e g a b ^ 2 = ![6, 2, 6, 2] g := by
  have tr : ∀ {R : Matrix SpinIndex SpinIndex ℝ}, R.transpose = R → R * R = R → ∑ a, ∑ b, R a b ^ 2 = ∑ a, R a a := fun {R} hs hi => by
    refine sum_congr rfl fun a _ => ?_
    conv_rhs => rw [← hi, Matrix.mul_apply]
    exact sum_congr rfl fun b _ => by rw [pow_two, show R b a = R a b from congrFun (congrFun hs a) b]
  have hJ : ∑ a, Jm e a a = 2 := by
    unfold Jm; rw [sum_comm]
    have k : ∀ i, ∑ a, ext (e i) a * ext (e i) a = 1 := fun i => by
      rw [ext_sum]; simp_rw [ext_em]; rw [he, ite_eq_left rfl]
    simp_rw [k]; simp
  have hP : ∀ g, ∑ a, P g a a = (d g : ℝ) := P_trace
  rw [tr (Q_symm g) (Q_idem he g)]
  fin_cases g
  · exact (hP 0).trans (by norm_num [d])
  · exact hJ
  · change ∑ a, (P 1 - Jm e) a a = 6
    simp_rw [Matrix.sub_apply]; rw [sum_sub_distrib, hP, hJ]; norm_num [d]
  · exact (hP 2).trans (by norm_num [d])
end Split

/-! ### The literal coefficients. -/

/-- The literal four-plane coefficient. -/
def Yt (X : Boson 2) (A : ColorIndex 2) (a b : Fin 16) : ℝ := ∑ t : Fin 4, originalHardyY pairedAlgebraData (planeLeft t) (planeRight t) X A a b

theorem Yt_eq (X : Boson 2) (A : ColorIndex 2) (a b : Fin 16) : Yt X A a b = Cx (fun k => X (k, A)) a b / 112 := by
  unfold Yt Cx cc
  simp_rw [Y_plane]
  rw [sum_comm, sum_div]
  exact sum_congr rfl fun k _ => by push_cast; rw [← mul_sum, ← sum_div]; ring

/-- `‖X‖²` and the share of the axis 8, per color. -/
def tq (X : Boson 2) (α β : ℝ) : ℝ := ∑ A : ColorIndex 2, ∑ k : SpaceIndex, (if k = 8 then β else α) * X (k, A) ^ 2

/-- **The split of the projected coefficients.** For every `X` there is a partition `Q e` with the square sums `486, 25·2, 438, 2` on the transverse axes and `0, 16·2, 96, 128` on the axis 8, in units of `112⁻²`. -/
theorem Y_split (X : Boson 2) : ∃ e : Fin 2 → Fin 8 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
    ∀ g, ∑ A : ColorIndex 2, ∑ r, ∑ a, (∑ b, Q e g a b * Yt X A b r) ^ 2 = tq X (![486, 50, 438, 2] g) (![0, 32, 96, 128] g) / 112 ^ 2 := by
  obtain ⟨e, he, hz⟩ := exists_pair fun s => ∑ a, (∑ k, X (k, s.1) * (u s.2 k a : ℝ)) • LinearMap.proj a
  have hz' : ∀ i (A : ColorIndex 2) m, ell (fun k => X (k, A)) m (e i) = 0 := fun i A m => by
    have h := hz i (A, m)
    rw [LinearMap.sum_apply] at h
    unfold ell; rw [← h]; exact sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨e, he, ?_⟩
  have old : ∀ g : Fin 3, ∑ A : ColorIndex 2, ∑ r, ∑ a, (∑ b, P g a b * Yt X A b r) ^ 2 = tq X (mo g 0) (mo g 8) / 112 ^ 2 := fun g => by
    unfold tq; rw [sum_div]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_comm]
    refine (Y_proj_sq g X A).trans ?_
    rw [sum_div]
    refine sum_congr rfl fun k _ => ?_
    have hk : (mo g k : ℝ) = if k = 8 then (mo g 8 : ℝ) else mo g 0 := by
      by_cases h : k = 8
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h]; unfold mo; rw [ite_eq_right h, ite_eq_right (by decide)]
    rw [hk]; ring
  have hJ : ∑ A : ColorIndex 2, ∑ r, ∑ a, (∑ b, Jm e a b * Yt X A b r) ^ 2 = tq X 50 32 / 112 ^ 2 := by
    unfold tq; rw [sum_div]
    refine sum_congr rfl fun A _ => ?_
    simp_rw [quad_Jm he]
    rw [sum_comm]
    have k : ∀ i, ∑ r, (∑ a, e i a * Yt X A (em a) r) ^ 2 = (∑ k : SpaceIndex, (if k = 8 then 16 else 25) * X (k, A) ^ 2) / 112 ^ 2 := fun i => by
      have k1 : ∀ r, (∑ a, e i a * Yt X A (em a) r) ^ 2 = (∑ a, e i a * Cx (fun k => X (k, A)) (em a) r) ^ 2 / 112 ^ 2 := fun r => by
        rw [← div_pow, sum_div]; exact congrArg (· ^ 2) (sum_congr rfl fun a _ => by rw [Yt_eq]; ring)
      simp_rw [k1]
      rw [← sum_div, factor]
      simp_rw [hz' i A]
      have k2 : ∑ a, e i a ^ 2 = 1 := by have h := he i i; rw [ite_eq_left rfl] at h; rw [← h]; exact sum_congr rfl fun a _ => pow_two _
      rw [k2]; simp
    simp_rw [k]
    rw [Fin.sum_univ_two, ← add_div, ← sum_add_distrib]
    refine congrArg (· / (112 : ℝ) ^ 2) (sum_congr rfl fun k _ => ?_)
    split_ifs <;> ring
  intro g
  fin_cases g
  · exact (old 0).trans (by norm_num [mo])
  · exact hJ
  · change ∑ A : ColorIndex 2, ∑ r, ∑ a, (∑ b, (P 1 - Jm e) a b * Yt X A b r) ^ 2 = tq X 438 96 / 112 ^ 2
    simp_rw [quad_rest he, sum_sub_distrib]
    have h : ∑ A : ColorIndex 2, ∑ r, ∑ a, (∑ b, P 1 a b * Yt X A b r) ^ 2 = tq X 488 128 / 112 ^ 2 := (old 1).trans (by norm_num [mo])
    rw [h, hJ, ← sub_div]
    refine congrArg (· / (112 : ℝ) ^ 2) ?_
    unfold tq; rw [← sum_sub_distrib]
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by split_ifs <;> ring
  · exact (old 2).trans (by norm_num [mo])

#print axioms Q_sq
#print axioms Y_split
end
end FCP.RankSplit
