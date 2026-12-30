import GroupedPairing
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPythonGammaRows
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG15OriginalTauCoefficientNormReduction
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG16FourPlaneIncidenceDiagnostic

/-! LOCAL CANDIDATE, not qualified. **The three projections on the charge index, and the projected coefficients of the four-plane `τ`**, for the original gamma matrices.

`D = Σ_t γ^{2t}γ^{2t+1}`, `B = −D²`. The projections `P 0, P 1, P 2` onto the eigenspaces `0, 4, 16` of `B` are `(B−4)(B−16)/64`, `B(16−B)/48`, `B(B−4)/192` (`P_poly`); they have ranks `6, 8, 2`.
In the source basis `4 P` has small integer entries. All matrix identities are checked by the kernel over the integers (`decide +kernel`, no axiom) and moved to the original matrices by `sourceGamma_entry`. -/
set_option autoImplicit false

namespace FCP.ChargeProjectors
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPythonGammaRows Finset FCP.GroupedPairing
open FCP.BFSSP3AuxHardyG2OriginalPlaneCoefficientTrace FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic

/-! ### Integer tables. -/

def tg (k : Fin 9) (a : Fin 16) : Fin 16 := pythonRowTarget k a
def sg (k : Fin 9) (a : Fin 16) : ℤ := pythonRowSign k a
/-- `γ^k`. -/
def e1 (k : Fin 9) (a b : Fin 16) : ℤ := if tg k a = b then sg k a else 0
/-- `γ^iγ^j`. -/
def e2 (i j : Fin 9) (a b : Fin 16) : ℤ := if tg j (tg i a) = b then sg i a * sg j (tg i a) else 0
/-- `γ^kγ^iγ^j`. -/
def e3 (k i j : Fin 9) (a b : Fin 16) : ℤ := if tg j (tg i (tg k a)) = b then sg k a * sg i (tg k a) * sg j (tg i (tg k a)) else 0

def v1 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, -1, 1]
def v2 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0]
/-- `4 P g`. -/
def n (g : Fin 3) (a b : Fin 16) : ℤ :=
  match g with
  | 0 => (if a = b ∧ 8 ≤ a.val then 4 else 0) - (v1 a * v1 b + v2 a * v2 b)
  | 1 => if a = b ∧ a.val < 8 then 4 else 0
  | 2 => v1 a * v1 b + v2 a * v2 b
/-- `D`. -/
def dd (a b : Fin 16) : ℤ := ∑ t : Fin 4, e2 (planeLeft t) (planeRight t) a b
/-- `112 ×` the coefficient of `x_k` in the plane `t`. -/
def c (t : Fin 4) (k : Fin 9) (a b : Fin 16) : ℤ := if k = planeLeft t then 7 * e1 (planeRight t) a b else if k = planeRight t then -7 * e1 (planeLeft t) a b else 2 * e3 k (planeLeft t) (planeRight t) a b
/-- `4 · 112 ×` the projected coefficient of `x_k` in the four-plane sum. -/
def pc (g : Fin 3) (k : Fin 9) (a b : Fin 16) : ℤ := ∑ r, n g a r * ∑ t, c t k r b
/-- The ranks. -/
def d : Fin 3 → ℤ := ![6, 8, 2]
/-- The moments `(a_g, b_g)`. -/
def mo (g : Fin 3) (k : Fin 9) : ℤ := if k = 8 then ![0, 128, 128] g else ![486, 488, 2] g

set_option maxRecDepth 100000 in
theorem n_symm : ∀ g a b, n g b a = n g a b := by decide +kernel
set_option maxRecDepth 100000 in
theorem n_mul : ∀ g h a b, ∑ r, n g a r * n h r b = if g = h then 4 * n g a b else 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem n_sum : ∀ a b, ∑ g, n g a b = if a = b then 4 else 0 := by decide +kernel
set_option maxRecDepth 100000 in
theorem n_trace : ∀ g, ∑ a, n g a a = 4 * d g := by decide +kernel
set_option maxRecDepth 100000 in
/-- `−D² = 4 P₁ + 16 P₂`. -/
theorem dd_sq : ∀ a b, ∑ r, dd a r * dd r b = -(n 1 a b + 4 * n 2 a b) := by decide +kernel
set_option maxRecDepth 100000 in
/-- **The projected coefficient table**, all `81` pairs in each group. -/
theorem pc_gram : ∀ g k l, ∑ a, ∑ b, pc g k a b * pc g l a b = if k = l then 16 * mo g k else 0 := by decide +kernel

/-! ### The original matrices. -/

/-- **The projections on the charge index.** -/
def P (g : Fin 3) : Matrix SpinIndex SpinIndex ℝ := fun a b => (n g a b : ℝ) / 4

theorem P_symm (g : Fin 3) : (P g).transpose = P g := by
  ext a b; exact congrArg (fun z : ℤ => (z : ℝ) / 4) (n_symm g a b)

theorem P_mul (g h : Fin 3) : P g * P h = if g = h then P g else 0 := by
  ext a b
  have k := congrArg (fun z : ℤ => (z : ℝ)) (n_mul g h a b)
  push_cast at k
  have e : (P g * P h) a b = (∑ r, (n g a r : ℝ) * n h r b) / 16 := by
    rw [Matrix.mul_apply, sum_div]; exact sum_congr rfl fun r _ => by unfold P; ring
  rw [e, k]; split_ifs
  · unfold P; ring
  · rw [zero_div]; rfl

theorem P_idem (g : Fin 3) : P g * P g = P g := by rw [P_mul, ite_eq_left rfl]

theorem P_sum : ∑ g, P g = 1 := by
  ext a b
  have k := congrArg (fun z : ℤ => (z : ℝ)) (n_sum a b)
  push_cast at k
  rw [Matrix.sum_apply, show ∑ g, P g a b = (∑ g, (n g a b : ℝ)) / 4 by rw [sum_div]; rfl, k, Matrix.one_apply]; split_ifs <;> norm_num

/-- **The ranks `6, 8, 2`**, as traces. -/
theorem P_trace (g : Fin 3) : (P g).trace = d g := by
  have k := congrArg (fun z : ℤ => (z : ℝ)) (n_trace g)
  push_cast at k
  rw [Matrix.trace, show ∑ a, (P g).diag a = (∑ a, (n g a a : ℝ)) / 4 by rw [sum_div]; rfl, k]; ring

/-- The sum of the squared entries. -/
theorem P_sq (g : Fin 3) : ∑ a, ∑ b, P g a b ^ 2 = d g := by
  rw [← P_trace, Matrix.trace]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Matrix.diag_apply, ← P_idem g, Matrix.mul_apply]
  exact sum_congr rfl fun b _ => by rw [pow_two, show P g b a = P g a b from congrFun (congrFun (P_symm g) a) b]

local notation "γ" => pairedAlgebraData.gamma

theorem γ_entry (k : Fin 9) (a b : Fin 16) : γ k a b = (e1 k a b : ℝ) := by
  rw [sourceGamma_entry]; unfold e1 tg sg; split_ifs <;> simp

theorem γ_mul (Z : Matrix (Fin 16) (Fin 16) ℝ) (k : Fin 9) (a b : Fin 16) : (γ k * Z) a b = (sg k a : ℝ) * Z (tg k a) b := by
  rw [Matrix.mul_apply, sum_eq_single (tg k a)]
  · rw [γ_entry]; unfold e1; rw [ite_eq_left rfl]
  · intro r _ hr; rw [γ_entry]; unfold e1; rw [ite_eq_right (Ne.symm hr), Int.cast_zero, zero_mul]
  · exact fun h => absurd (mem_univ _) h

theorem γ_two (i j : Fin 9) (a b : Fin 16) : (γ i * γ j) a b = (e2 i j a b : ℝ) := by
  rw [γ_mul, γ_entry]; unfold e1 e2; split_ifs <;> push_cast <;> ring

theorem γ_three (k i j : Fin 9) (a b : Fin 16) : (γ k * γ i * γ j) a b = (e3 k i j a b : ℝ) := by
  rw [Matrix.mul_assoc, γ_mul, γ_two]; unfold e2 e3; split_ifs <;> push_cast <;> ring

/-- `D = Σ_t γ^{2t}γ^{2t+1}`. -/
def D : Matrix SpinIndex SpinIndex ℝ := ∑ t : Fin 4, γ (planeLeft t) * γ (planeRight t)

/-- `−D² = 4 P₁ + 16 P₂`. -/
theorem D_sq : -(D * D) = (4 : ℝ) • P 1 + (16 : ℝ) • P 2 := by
  have hD : ∀ a b, D a b = (dd a b : ℝ) := fun a b => by
    unfold D dd; rw [Matrix.sum_apply]; push_cast; exact sum_congr rfl fun t _ => γ_two _ _ a b
  ext a b
  have k := congrArg (fun z : ℤ => (z : ℝ)) (dd_sq a b)
  push_cast at k
  rw [Matrix.neg_apply, Matrix.mul_apply]
  simp_rw [hD]
  rw [k, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; unfold P; ring

/-- **The projections are the stated polynomials** in `B = −D²`. -/
theorem P_poly : P 0 = (1 / 64 : ℝ) • ((-(D * D) - (4 : ℝ) • 1) * (-(D * D) - (16 : ℝ) • 1)) ∧ P 1 = (1 / 48 : ℝ) • (-(D * D) * ((16 : ℝ) • 1 - -(D * D))) ∧
    P 2 = (1 / 192 : ℝ) • (-(D * D) * (-(D * D) - (4 : ℝ) • 1)) := by
  have h1 : (1 : Matrix SpinIndex SpinIndex ℝ) = P 0 + P 1 + P 2 := by rw [← P_sum, Fin.sum_univ_three]
  have m : ∀ g h : Fin 3, P g * P h = if g = h then P g else 0 := P_mul
  have m00 := m 0 0; have m01 := m 0 1; have m02 := m 0 2; have m10 := m 1 0; have m11 := m 1 1; have m12 := m 1 2; have m20 := m 2 0; have m21 := m 2 1; have m22 := m 2 2
  simp only [Fin.isValue, reduceIte, show ¬((0 : Fin 3) = 1) by decide, show ¬((0 : Fin 3) = 2) by decide, show ¬((1 : Fin 3) = 0) by decide, show ¬((1 : Fin 3) = 2) by decide, show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide] at m00 m01 m02 m10 m11 m12 m20 m21 m22
  rw [D_sq, h1]
  generalize P 0 = p at *; generalize P 1 = q at *; generalize P 2 = r at *
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_mul_assoc, mul_smul_comm, m00, m01, m02, m10, m11, m12, m20, m21, m22, smul_zero]
    module

/-! ### The coefficients of `τ`. -/

/-- The literal coefficient of `x_k` in `112 ×` the `Y` of one plane. -/
theorem Y_plane (t : Fin 4) (X : Boson 2) (A : ColorIndex 2) (a b : Fin 16) : originalHardyY pairedAlgebraData (planeLeft t) (planeRight t) X A a b = ∑ k, X (k, A) * ((c t k a b : ℝ) / 112) := by
  have hne : planeLeft t ≠ planeRight t := fun h => by
    have h' : 2 * t.val = 2 * t.val + 1 := congrArg Fin.val h
    omega
  have e : ∀ k : Fin 9, X (k, A) * ((c t k a b : ℝ) / 112) = (if k = planeLeft t then X (k, A) * (e1 (planeRight t) a b : ℝ) / 16 else 0) - (if k = planeRight t then X (k, A) * (e1 (planeLeft t) a b : ℝ) / 16 else 0) +
      (1 / 56 : ℝ) * (if k ≠ planeLeft t ∧ k ≠ planeRight t then X (k, A) * (e3 k (planeLeft t) (planeRight t) a b : ℝ) else 0) := fun k => by
    unfold c
    by_cases h1 : k = planeLeft t
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (c := k = planeRight t) fun h => hne (h1.symm.trans h), ite_eq_right fun h => h.1 h1]; push_cast; ring
    by_cases h2 : k = planeRight t
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, ite_eq_right fun h => h.2 h2]; push_cast; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨h1, h2⟩]; push_cast; ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), ← mul_sum, ← sum_filter]
  unfold originalHardyY
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply, γ_entry, γ_entry]
  simp only [smul_eq_mul, Matrix.smul_apply, γ_three]
  ring

/-- **The projected coefficients** of the literal four-plane sum. -/
theorem Y_proj (g : Fin 3) (X : Boson 2) (A : ColorIndex 2) (a b : Fin 16) :
    ∑ r, P g a r * ∑ t : Fin 4, originalHardyY pairedAlgebraData (planeLeft t) (planeRight t) X A r b = ∑ k, X (k, A) * ((pc g k a b : ℝ) / 448) := by
  simp_rw [Y_plane]
  have e : ∀ k, X (k, A) * ((pc g k a b : ℝ) / 448) = ∑ r, P g a r * ∑ t, X (k, A) * ((c t k r b : ℝ) / 112) := fun k => by
    unfold pc P; push_cast
    rw [sum_div, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_sum, ← sum_div]; ring
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_sum, sum_comm]

/-- The squared projected coefficients at one color. -/
theorem Y_proj_sq (g : Fin 3) (X : Boson 2) (A : ColorIndex 2) : ∑ a, ∑ b, (∑ r, P g a r * ∑ t : Fin 4, originalHardyY pairedAlgebraData (planeLeft t) (planeRight t) X A r b) ^ 2 = ∑ k, (mo g k : ℝ) / 112 ^ 2 * X (k, A) ^ 2 := by
  simp_rw [Y_proj]
  rw [← Fintype.sum_prod_type' (f := fun a b => (∑ k, X (k, A) * ((pc g k a b : ℝ) / 448)) ^ 2)]
  refine quad_diag (fun (k : Fin 9) (i : Fin 16 × Fin 16) => (pc g k i.1 i.2 : ℝ) / 448) _ (fun k l => ?_) (fun k => X (k, A))
  have h := congrArg (fun z : ℤ => (z : ℝ)) (pc_gram g k l)
  push_cast at h
  rw [Fintype.sum_prod_type, show ∑ a, ∑ b, (pc g k a b : ℝ) / 448 * ((pc g l a b : ℝ) / 448) = (∑ a, ∑ b, (pc g k a b : ℝ) * pc g l a b) / 448 ^ 2 by
    rw [sum_div]; refine sum_congr rfl fun a _ => ?_
    rw [sum_div]; exact sum_congr rfl fun b _ => by ring, h]
  split_ifs <;> ring

#print axioms P_trace
#print axioms P_poly
#print axioms Y_proj
#print axioms Y_proj_sq
end
end FCP.ChargeProjectors
