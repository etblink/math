import FrozenForm
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.IBIG1BOriginalSignedCross
import OAI.MathematicalPhysics.BFSS.FermionQuantization

/-! LOCAL CANDIDATE, not qualified. The one-body matrices of the original SU(2) model at a rank-one configuration, for any unit
colour vector `n` and any five distinct axes. -/
set_option autoImplicit false

namespace FCP.FrozenSource
noncomputable section
open Finset Matrix OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData OAI.BFSSGamma FCP.FrozenInequality FCP.FrozenForm
open scoped Kronecker

variable {N : ℕ} (M : AlgebraData N)

/-- Complexified gamma matrix. -/
def g (i : SpaceIndex) : Matrix SpinIndex SpinIndex ℂ := (M.gamma i).map Complex.ofRealHom

theorem g_sq (i : SpaceIndex) : g M i * g M i = 1 := by
  unfold g
  rw [← Matrix.map_mul (f := Complex.ofRealHom), gamma_sq M.gamma M.gamma_clifford]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem g_anti {i j : SpaceIndex} (h : i ≠ j) : g M i * g M j = -(g M j * g M i) := by
  unfold g
  rw [← Matrix.map_mul (f := Complex.ofRealHom), ← Matrix.map_mul (f := Complex.ofRealHom), gamma_anti M.gamma M.gamma_clifford h]
  ext a b
  exact Complex.ofReal_neg _

theorem g_transpose (i : SpaceIndex) : (g M i).transpose = g M i := by
  unfold g
  rw [← Matrix.transpose_map, (M.gamma_symmetric i).eq]

theorem g_hermitian (i : SpaceIndex) : (g M i).IsHermitian := by
  ext a b
  simp only [g, Matrix.conjTranspose_apply, Matrix.map_apply]
  rw [(M.gamma_symmetric i).apply]
  exact Complex.conj_ofReal _

/-- Twice the spin in a plane. -/
def spin2 (i j : SpaceIndex) : Matrix SpinIndex SpinIndex ℂ := (-Complex.I) • (g M i * g M j)

theorem spin2_transpose {i j : SpaceIndex} (h : i ≠ j) : (spin2 M i j).transpose = -spin2 M i j := by
  unfold spin2
  rw [Matrix.transpose_smul, Matrix.transpose_mul, g_transpose, g_transpose, g_anti M h, smul_neg, neg_neg]

theorem spin2_hermitian {i j : SpaceIndex} (h : i ≠ j) : (spin2 M i j).IsHermitian := by
  change (spin2 M i j).conjTranspose = _
  unfold spin2
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (g_hermitian M i).eq, (g_hermitian M j).eq, g_anti M h.symm]
  simp

theorem spin2_sq {i j : SpaceIndex} (h : i ≠ j) : spin2 M i j * spin2 M i j = 1 := by
  unfold spin2
  have e : g M i * g M j * (g M i * g M j) = -1 := by
    rw [mul_assoc, ← mul_assoc (g M j), g_anti M h.symm, neg_mul, mul_neg, mul_assoc, g_sq, mul_one, g_sq]
  rw [smul_mul_smul_comm, e, neg_mul_neg, Complex.I_mul_I, neg_smul, one_smul, neg_neg]

theorem pair_comm_g {i j k : SpaceIndex} (h1 : k ≠ i) (h2 : k ≠ j) : g M k * (g M i * g M j) = g M i * g M j * g M k := by
  rw [← mul_assoc, g_anti M h1, neg_mul, mul_assoc, g_anti M h2, mul_neg, neg_neg, mul_assoc]

theorem spin2_comm {i j k l : SpaceIndex} (h1 : k ≠ i) (h2 : k ≠ j) (h3 : l ≠ i) (h4 : l ≠ j) :
    spin2 M i j * spin2 M k l = spin2 M k l * spin2 M i j := by
  unfold spin2
  rw [smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  rw [mul_assoc (g M k), pair_comm_g M h3 h4, ← mul_assoc (g M k), pair_comm_g M h1 h2, mul_assoc, mul_assoc, mul_assoc]

/-! ### Colour. -/
def eps (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (n 2 : ℂ), -(n 1 : ℂ); -(n 2 : ℂ), 0, (n 0 : ℂ); (n 1 : ℂ), -(n 0 : ℂ), 0]
def line (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun a b => (n a : ℂ) * n b

theorem eps_transpose (n : Fin 3 → ℝ) : (eps n).transpose = -eps n := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [eps]
theorem line_transpose (n : Fin 3 → ℝ) : (line n).transpose = line n := by
  ext a b; simp [line, mul_comm]
theorem eps_conj (n : Fin 3 → ℝ) : (eps n).conjTranspose = -eps n := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [eps]
theorem line_conj (n : Fin 3 → ℝ) : (line n).conjTranspose = line n := by
  ext a b; simp [line, mul_comm]

theorem unit_cast {n : Fin 3 → ℝ} (hn : ∑ a, n a ^ 2 = 1) : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
  rw [Fin.sum_univ_three] at hn
  exact_mod_cast hn

theorem eps_sq {n : Fin 3 → ℝ} (hn : ∑ a, n a ^ 2 = 1) : eps n * eps n = line n - 1 := by
  have h := unit_cast hn
  ext a b
  fin_cases a <;> fin_cases b <;> simp [eps, line, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | linear_combination (-1 : ℂ) * h | ring1
theorem line_sq {n : Fin 3 → ℝ} (hn : ∑ a, n a ^ 2 = 1) : line n * line n = line n := by
  have h := unit_cast hn
  ext a b
  simp only [line, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
  linear_combination (n a : ℂ) * n b * h
theorem eps_line (n : Fin 3 → ℝ) : eps n * line n = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [eps, line, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
theorem line_eps (n : Fin 3 → ℝ) : line n * eps n = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [eps, line, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-! ### The one-body matrices. -/
def beta (o : SpaceIndex) (n : Fin 3 → ℝ) : Matrix (SpinIndex × Fin 3) (SpinIndex × Fin 3) ℂ := (Complex.I • g M o) ⊗ₖ eps n
def light (n : Fin 3 → ℝ) : Matrix (SpinIndex × Fin 3) (SpinIndex × Fin 3) ℂ := (1 : Matrix SpinIndex SpinIndex ℂ) ⊗ₖ line n
def spin (i j : SpaceIndex) : Matrix (SpinIndex × Fin 3) (SpinIndex × Fin 3) ℂ := spin2 M i j ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)

theorem kron_neg_right {A : Matrix SpinIndex SpinIndex ℂ} {B : Matrix (Fin 3) (Fin 3) ℂ} : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp
theorem kron_neg_left {A : Matrix SpinIndex SpinIndex ℂ} {B : Matrix (Fin 3) (Fin 3) ℂ} : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp
theorem kron_transpose (A : Matrix SpinIndex SpinIndex ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    (A ⊗ₖ B).transpose = A.transpose ⊗ₖ B.transpose := rfl

theorem oneBody {n : Fin 3 → ℝ} (hn : ∑ a, n a ^ 2 = 1) {o a b c d : SpaceIndex} (h : Axes o a b c d) :
    OneBody (beta M o n) (light n) (spin M a b) (spin M c d) := by
  have hq := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hq
  obtain ⟨⟨oa, ob, oc, od⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := hq
  have cb : ∀ {i j : SpaceIndex}, o ≠ i → o ≠ j → beta M o n * spin M i j = spin M i j * beta M o n := fun h1 h2 => by
    unfold beta spin
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
    congr 1
    unfold spin2
    rw [smul_mul_smul_comm, smul_mul_smul_comm, pair_comm_g M h1 h2, mul_comm Complex.I]
  have cl : ∀ i j : SpaceIndex, light n * spin M i j = spin M i j * light n := fun i j => by
    unfold light spin
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]
  have sq : ∀ {i j : SpaceIndex}, i ≠ j → spin M i j * spin M i j = 1 := fun h1 => by
    unfold spin
    rw [← Matrix.mul_kronecker_mul, spin2_sq M h1, mul_one, Matrix.one_kronecker_one]
  have hh : ∀ {i j : SpaceIndex}, i ≠ j → (spin M i j).IsHermitian := fun h1 => by
    change (spin M _ _).conjTranspose = _
    unfold spin
    rw [Matrix.conjTranspose_kronecker, (spin2_hermitian M h1).eq, Matrix.conjTranspose_one]
  have ht : ∀ {i j : SpaceIndex}, i ≠ j → (spin M i j).transpose = -spin M i j := fun h1 => by
    unfold spin
    rw [kron_transpose, spin2_transpose M h1, Matrix.transpose_one, kron_neg_left]
  refine ⟨?_, ?_, hh ab, hh cd, ?_, ?_, ht ab, ht cd, ?_, ?_, sq ab, sq cd, ?_, cb oa ob, cb oc od, cl a b, cl c d, ?_, ?_⟩
  · change (beta M o n).conjTranspose = _
    unfold beta
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_smul, (g_hermitian M o).eq, eps_conj, kron_neg_right, ← kron_neg_left,
      ← neg_smul]
    simp
  · change (light n).conjTranspose = _
    unfold light
    rw [Matrix.conjTranspose_kronecker, line_conj, Matrix.conjTranspose_one]
  · unfold beta
    rw [kron_transpose, eps_transpose, Matrix.transpose_smul, g_transpose, kron_neg_right]
  · unfold light
    rw [kron_transpose, line_transpose, Matrix.transpose_one]
  · unfold beta light
    rw [← Matrix.mul_kronecker_mul, eps_sq hn, smul_mul_smul_comm, g_sq, Complex.I_mul_I, ← Matrix.one_kronecker_one]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.kronecker_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · unfold light
    rw [← Matrix.mul_kronecker_mul, line_sq hn, mul_one]
  · unfold spin
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, spin2_comm M (Ne.symm ac) (Ne.symm bc) (Ne.symm ad) (Ne.symm bd)]
  · unfold beta light
    rw [← Matrix.mul_kronecker_mul, eps_line, Matrix.kronecker_zero]
  · unfold beta light
    rw [← Matrix.mul_kronecker_mul, line_eps, Matrix.kronecker_zero]

theorem trace_zero_of_transpose {R : Type*} [Fintype R] (A : Matrix R R ℂ) (h : A.transpose = -A) : A.trace = 0 := by
  have h1 := Matrix.trace_transpose A
  rw [h, Matrix.trace_neg] at h1
  exact self_eq_neg.mp h1.symm

theorem four_trace {a b c d : SpaceIndex} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) : (spin2 M a b * spin2 M c d).trace = 0 := by
  have e : g M a * (spin2 M a b * spin2 M c d) * g M a = -(spin2 M a b * spin2 M c d) := by
    have e1 : g M a * spin2 M a b = -(spin2 M a b * g M a) := by
      unfold spin2
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc, g_anti M ab.symm, mul_neg, smul_neg, neg_neg]
    have e2 : g M a * spin2 M c d = spin2 M c d * g M a := by
      unfold spin2
      rw [mul_smul_comm, smul_mul_assoc, pair_comm_g M ac ad]
    rw [← mul_assoc, e1, neg_mul, mul_assoc (spin2 M a b), e2, neg_mul, mul_assoc, mul_assoc, g_sq, mul_one]
  have t := Matrix.trace_mul_cycle (g M a) (spin2 M a b * spin2 M c d) (g M a)
  rw [e, g_sq, one_mul, Matrix.trace_neg] at t
  exact self_eq_neg.mp t.symm

/-- The trace of the sum of projections is `20`: the constant `-10` of the fermion inequality. -/
theorem oneBody_trace {n : Fin 3 → ℝ} (hn : ∑ a, n a ^ 2 = 1) {o a b c d : SpaceIndex} (h : Axes o a b c d) :
    (OneBody.P (beta M o n) (light n) (spin M a b) (spin M c d)).trace = ((20 : ℝ) : ℂ) := by
  rw [(oneBody M hn h).P_trace]
  have hq := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hq
  obtain ⟨-, ⟨ab, ac, ad⟩, -, -⟩ := hq
  have te : (eps n).trace = 0 := trace_zero_of_transpose _ (eps_transpose n)
  have tl : (line n).trace = 1 := by
    have h1 := unit_cast hn
    simp only [line, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_three]
    linear_combination h1
  have t1 : ∀ i j, (beta M o n * spin M i j).trace = 0 := fun i j => by
    unfold beta spin
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, mul_one, te, mul_zero]
  have t2 : (light n * (spin M a b * spin M c d)).trace = 0 := by
    unfold light spin
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, Matrix.trace_kronecker, four_trace M ab ac ad, zero_mul]
  have t3 : (light n).trace = 16 := by
    unfold light
    rw [Matrix.trace_kronecker, tl, Matrix.trace_one, Fintype.card_fin]
    norm_num
  rw [t1, t1, t2, t3, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  norm_num

/-! ### The original fermion field at a rank-one configuration. -/

/-- `x = r e_o ⊗ n`. -/
def rankOne (o : SpaceIndex) (r : ℝ) (n : Fin 3 → ℝ) : Boson 2 := WithLp.toLp 2 fun p => if p.1 = o then r * n p.2 else 0

theorem eps_eq (n : Fin 3 → ℝ) (a b : Fin 3) : eps n a b = -((∑ c, FCP.BFSSSU2.epsilon3 b a c * n c : ℝ) : ℂ) := by
  fin_cases a <;> fin_cases b <;> simp [eps, FCP.BFSSSU2.epsilon3, Fin.sum_univ_three]

/-- **`B(r e_o ⊗ n) = ½ √2 r Σ β_rs θ_r θ_s`** for the massless fermion field, structure constants `√2 ε`. -/
theorem fermionField_rankOne (M : AlgebraData 2) (hM : ∀ A B C, M.structureConstant A B C = Real.sqrt 2 * FCP.BFSSSU2.epsilon3 A B C)
    (o : SpaceIndex) (r : ℝ) (n : Fin 3 → ℝ) (z : Fermion 2) : M.deformedFermionField 1 0 (rankOne o r n) z =
      ((1 / 2 * (Real.sqrt 2 * r) : ℝ) : ℂ) • ∑ p : FrequencyIndex 2, ∑ q : FrequencyIndex 2,
        beta M o n p q • M.theta p.1 p.2 (M.theta q.1 q.2 z) := by
  have hc : ∀ p q : FrequencyIndex 2, (∑ j : SpaceIndex, ∑ C : ColorIndex 2,
      M.structureConstant q.2 p.2 C * rankOne o r n (j, C) * M.gamma j p.1 q.1) =
      Real.sqrt 2 * r * (∑ c, FCP.BFSSSU2.epsilon3 q.2 p.2 c * n c) * M.gamma o p.1 q.1 := fun p q => by
    rw [sum_eq_single o (fun j _ hj => sum_eq_zero fun C _ => by simp [rankOne, hj]) (by simp), mul_sum, sum_mul]
    refine sum_congr rfl fun C _ => ?_
    rw [hM]
    simp only [rankOne, ite_true]
    ring
  have hf := congrArg (fun T : Fermion 2 →L[ℝ] Fermion 2 => T z) (M.deformedFermionField_bracket (rankOne o r n))
  rw [← M.frequency_bracket_contraction] at hf
  have he : ∀ p q : FrequencyIndex 2, -Complex.I / 2 * ((Real.sqrt 2 * r * (∑ c, FCP.BFSSSU2.epsilon3 q.2 p.2 c * n c) *
      M.gamma o p.1 q.1 : ℝ) : ℂ) = ((1 / 2 * (Real.sqrt 2 * r) : ℝ) : ℂ) * beta M o n p q := fun p q => by
    change _ = _ * (Complex.I * ((M.gamma o p.1 q.1 : ℝ) : ℂ) * eps n p.2 q.2)
    rw [eps_eq]
    push_cast
    ring
  have ev : ∀ (c : ℂ) (K : FrequencyIndex 2 → FrequencyIndex 2 → ℂ) (T : FrequencyIndex 2 → FrequencyIndex 2 → (Fermion 2 →L[ℂ] Fermion 2)),
      ((c • ∑ p, ∑ q, K p q • T p q).restrictScalars ℝ) z = ∑ p, ∑ q, (c * K p q) • T p q z := fun c K T => by
    change (c • ∑ p, ∑ q, K p q • T p q) z = _
    simp only [_root_.smul_apply, _root_.sum_apply, smul_sum, smul_smul]
  refine hf.trans ((ev _ _ _).trans ?_)
  rw [smul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [hc p q, he p q, smul_smul]
  rfl

/-- The hypothesis on structure constants holds for the original paired model. -/
theorem paired_structureConstant (A B C : ColorIndex 2) :
    FCP.BFSSSU2GaugeG1A.pairedAlgebraData.structureConstant A B C = Real.sqrt 2 * FCP.BFSSSU2.epsilon3 A B C :=
  FCP.BFSSIBIG1BOriginalSignedCross.pairedColor_structureConstant A B C

#print axioms oneBody
#print axioms oneBody_trace
#print axioms fermionField_rankOne
#print axioms paired_structureConstant
end
end FCP.FrozenSource
