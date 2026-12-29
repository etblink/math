import MixedTransport

/-! LOCAL CANDIDATE, not qualified. **The eight polarizations together, at every rank-one point.** The covering lemma `MixedTypeCore.cover` and the exact norm give
`Σ ‖Φx(pol i z, pol i w)(n⊗q) Zp(n⊗q)‖² ≥ 32 z₀² / 8^(2m)`, `pol` the identity and the seven quarter turns. The bound is uniform in `n`, `q`; it is the pointwise input of the lower bound on good shells. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.MixedCover
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.MixedAlgebra FCP.MixedType FCP.FrameField FCP.AnchorLevels FCP.MixedTransport Finset FCP.BFSSP3AuxHardyG18HBD7
local notation "M" => pairedAlgebraData

/-- The original polarization for `i = 8`, its quarter turn in the plane `(i,8)` otherwise. -/
def pol (i : Fin 9) (u : Fin 9 → ℂ) : Fin 9 → ℂ := if i = 8 then u else turned i u

theorem dz_eq (n : Fin 9 → ℝ) (u : Fin 9 → ℂ) : dz n u = ∑ l, u l * (n l : ℂ) := rfl

/-- `Σ_l n_l² = 1` is kept by a turn. -/
theorem unit_turn {O : Matrix (Fin 9) (Fin 9) ℝ} (h : O * O.transpose = 1) {n : Fin 9 → ℝ} (hn : ∑ l, n l ^ 2 = 1) : ∑ k, tr O n k ^ 2 = 1 := by
  have k : ∀ a b, ∑ k, O a k * O b k = if a = b then 1 else 0 := fun a b => by
    have e := congrFun (congrFun h a) b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using e
  rw [← hn]
  simp only [tr, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have e : ∀ b, ∑ k, O a k * n a * (O b k * n b) = (if a = b then 1 else 0) * (n a * n b) := fun b => by
    rw [← k, sum_mul]; exact sum_congr rfl fun k _ => by ring
  simp only [e, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- For the source polarizations: `val ≥ 2 |z·n|^{2(2m+1)}` at a unit vector. -/
theorem val_lower {n : Fin 9 → ℝ} (hn : ∑ l, n l ^ 2 = 1) (m : ℕ) : 2 * (‖dz n zv‖ ^ 2) ^ (2 * m + 1) ≤ MixedTransport.val n m zv wv := by
  obtain ⟨a, b⟩ := zw_values n
  have h : n 8 ^ 2 + n 7 ^ 2 + (n 6 ^ 2 + n 5 ^ 2) ≤ 1 := by
    rw [← hn, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
    change _ ≤ n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + n 3 ^ 2 + n 4 ^ 2 + n 5 ^ 2 + n 6 ^ 2 + n 7 ^ 2 + n 8 ^ 2
    nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2), sq_nonneg (n 3), sq_nonneg (n 4)]
  rw [b m, a, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem pol_lower {n : Fin 9 → ℝ} (hn : ∑ l, n l ^ 2 = 1) (m : ℕ) (i : Fin 9) : 2 * (‖dz n (pol i zv)‖ ^ 2) ^ (2 * m + 1) ≤ MixedTransport.val n m (pol i zv) (pol i wv) := by
  unfold pol
  by_cases hi : i = 8
  · rw [ite_eq_left hi, ite_eq_left hi]; exact val_lower hn m
  · rw [ite_eq_right hi, ite_eq_right hi, ← quarter i hi, ← quarter i hi]
    have o := realSpatialPlaneRotation_orthogonal i (Real.pi / 2)
    unfold Sm
    rw [val_turn o.1, dz_turn]
    exact val_lower (unit_turn o.2 hn) m

/-- **The eight-polarization bound at every rank-one unit point.** -/
theorem eight_lower {n : Fin 9 → ℝ} {q : Fin 3 → ℝ} (hn : ∑ i, n i ^ 2 = 1) (hq : ∑ b, q b ^ 2 = 1) (m : ℕ) :
    32 * z₀ ^ 2 / 8 ^ (2 * m) ≤ ∑ i ∈ univ.erase (7 : Fin 9), ‖Φx M m (pol i zv) (pol i wv) (valley 1 n q) (Zp (valley 1 n q))‖ ^ 2 := by
  have c : 1 ≤ ∑ i ∈ univ.erase (7 : Fin 9), ‖dz n (pol i zv)‖ ^ 2 := by
    have h := cover n
    have e : (univ.erase (7 : Fin 9)) = insert 8 ((univ.erase 8).erase 7) := by decide
    rw [e, sum_insert (by decide)]
    have s : ∑ i ∈ (univ.erase (8 : Fin 9)).erase 7, ‖dz n (pol i zv)‖ ^ 2 = ∑ i ∈ (univ.erase (8 : Fin 9)).erase 7, ‖∑ l, turned i zv l * (n l : ℂ)‖ ^ 2 :=
      sum_congr rfl fun i hi => by
        unfold pol; rw [ite_eq_right (mem_erase.mp (mem_erase.mp hi).2).1]; rfl
    have s8 : ‖dz n (pol 8 zv)‖ ^ 2 = ‖∑ l, zv l * (n l : ℂ)‖ ^ 2 := by unfold pol; rw [ite_eq_left rfl]; rfl
    rw [s, s8, h, hn]; nlinarith [sq_nonneg (n 7)]
  have p := pow_sum_div_card_le_sum_pow (s := univ.erase (7 : Fin 9)) (f := fun i => ‖dz n (pol i zv)‖ ^ 2) (fun i _ => sq_nonneg _) (2 * m)
  have k : ((univ.erase (7 : Fin 9)).card : ℝ) = 8 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; norm_num
  rw [k] at p
  have p' : 1 / 8 ^ (2 * m) ≤ ∑ i ∈ univ.erase (7 : Fin 9), (‖dz n (pol i zv)‖ ^ 2) ^ (2 * m + 1) :=
    (div_le_div_of_nonneg_right (one_le_pow₀ c) (by positivity)).trans p
  have z : 0 ≤ 16 * z₀ ^ 2 := by positivity
  calc 32 * z₀ ^ 2 / 8 ^ (2 * m) = 16 * z₀ ^ 2 * (2 * (1 / 8 ^ (2 * m))) := by ring
    _ ≤ 16 * z₀ ^ 2 * ∑ i ∈ univ.erase (7 : Fin 9), 2 * (‖dz n (pol i zv)‖ ^ 2) ^ (2 * m + 1) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p' (by norm_num)) z
    _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun i _ => by rw [rank_one_norm hn hq]; exact mul_le_mul_of_nonneg_left (pol_lower hn m i) z

#print axioms eight_lower
end
end FCP.MixedCover
