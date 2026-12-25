import PhaseCalc
import FieldBound

/-! LOCAL CANDIDATE, not qualified. Obligation S7: derivatives of the filtered vector, with explicit bounds.

`T x = f(x)/r` for a field `f` linear in `x` with `‖f x‖ ≤ 60 r` and `‖A p‖ ≤ 12` in each direction. For `k` factors:
`‖∂_p P‖ ≤ k 72^k / r`, `‖∂_p² P‖ ≤ 4 k² 72^k / r²`. No commutation is used. -/
set_option autoImplicit false

namespace FCP.FilterCalc
noncomputable section
open LineCalc PhaseCalc PairLevels Finset Polynomial
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸]

/-- The field divided by the radius. -/
def T (f : B → 𝔸) (x : B) : 𝔸 := (1 / ‖x‖) • f x

theorem coord_le (x : B) (p : Fin 9 × Fin 3) : |x p| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x p

omit [NormOneClass 𝔸] in
/-- `T` and its derivatives. -/
theorem T_calc {f : B → 𝔸} {A : Fin 9 × Fin 3 → 𝔸} (hf : ∀ x, f x = ∑ p, x p • A p) (hb : ∀ x, ‖f x‖ ≤ 60 * ‖x‖) (hA : ∀ p, ‖A p‖ ≤ 12) :
    ∃ T₁ T₂ : Fin 9 × Fin 3 → B → 𝔸, D2 (T f) T₁ T₂ ∧ ∀ x ≠ 0, ‖T f x‖ ≤ 60 ∧ ∀ p, ‖T₁ p x‖ ≤ 72 / ‖x‖ ∧ ‖T₂ p x‖ ≤ 288 / ‖x‖ ^ 2 := by
  have hadd : ∀ (x : B) (t : ℝ) p, f (x + t • e p) = f x + t • A p := fun x t p => by
    rw [hf, hf]
    have h1 : ∀ q, (x + t • e p) q • A q = x q • A q + if q = p then t • A q else 0 := fun q => by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, add_smul]
      congr 1; split_ifs <;> simp
    simp only [h1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have hf2 : D2 f (fun p _ => A p) (fun _ _ => 0) := fun p => ⟨fun x _ => by
      simp only [hadd]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A p)).const_add (f x), D1.const _⟩
  refine ⟨_, _, inv_D2.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf2, fun x hx => ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h0 := hb x
  refine ⟨?_, fun p => ⟨?_, ?_⟩⟩
  · change ‖(1 / ‖x‖) • f x‖ ≤ 60
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hr]; linarith
  · simp only [ContinuousLinearMap.lsmul_apply]
    have hx1 := coord_le x p
    have a1 : ‖(-(x p / ‖x‖ ^ 3)) • f x‖ ≤ 60 / ‖x‖ := by
      rw [norm_smul, norm_neg, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x‖ ^ 3)]
      calc |x p| / ‖x‖ ^ 3 * ‖f x‖ ≤ ‖x‖ / ‖x‖ ^ 3 * (60 * ‖x‖) := by gcongr
        _ = _ := by field_simp
    have a2 : ‖(1 / ‖x‖) • A p‖ ≤ 12 / ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 1 / ‖x‖ * ‖A p‖ ≤ 1 / ‖x‖ * 12 := by gcongr; exact hA p
        _ = _ := by ring
    refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_)); ring
  · simp only [ContinuousLinearMap.lsmul_apply, smul_zero, add_zero]
    have hx1 := coord_le x p
    have hx2 : x p ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hx1).1]) (abs_le.mp hx1).2
    have a1 : ‖(-(1 / ‖x‖ ^ 3) + 3 * x p ^ 2 / ‖x‖ ^ 5) • f x‖ ≤ 240 / ‖x‖ ^ 2 := by
      have : ‖-(1 / ‖x‖ ^ 3) + 3 * x p ^ 2 / ‖x‖ ^ 5‖ ≤ 4 / ‖x‖ ^ 3 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        calc 1 / ‖x‖ ^ 3 + 3 * x p ^ 2 / ‖x‖ ^ 5 ≤ 1 / ‖x‖ ^ 3 + 3 * ‖x‖ ^ 2 / ‖x‖ ^ 5 := by gcongr
          _ = _ := by field_simp; ring
      rw [norm_smul]
      calc _ ≤ 4 / ‖x‖ ^ 3 * (60 * ‖x‖) := by gcongr
        _ = _ := by field_simp; ring
    have a2 : ‖(2 : ℝ) • (-(x p / ‖x‖ ^ 3)) • A p‖ ≤ 24 / ‖x‖ ^ 2 := by
      rw [norm_smul, norm_smul, norm_neg, norm_div, Real.norm_eq_abs (x p), Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x‖ ^ 3), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * (|x p| / ‖x‖ ^ 3 * ‖A p‖) ≤ 2 * (‖x‖ / ‖x‖ ^ 3 * 12) := by gcongr; exact hA p
        _ = _ := by field_simp; ring
    refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
    rw [← add_div]; gcongr; norm_num

/-- Products of `k` factors `T - a_j`. -/
theorem ladder_calc {F : B → 𝔸} {T₁ T₂ : Fin 9 × Fin 3 → B → 𝔸} (hT : D2 F T₁ T₂) (hb : ∀ x ≠ 0, ‖F x‖ ≤ 60 ∧ ∀ p, ‖T₁ p x‖ ≤ 72 / ‖x‖ ∧ ‖T₂ p x‖ ≤ 288 / ‖x‖ ^ 2) {ν a : ℝ} (k : ℕ) (ha : ∀ j < k, |a + 2 * j * ν| ≤ 12) :
    ∃ P₁ P₂ : Fin 9 × Fin 3 → B → 𝔸, D2 (fun x => aeval (F x) (Levels.ladder ν a k)) P₁ P₂ ∧
      ∀ x ≠ 0, ‖aeval (F x) (Levels.ladder ν a k)‖ ≤ 72 ^ k ∧ ∀ p, ‖P₁ p x‖ ≤ k * 72 ^ k / ‖x‖ ∧ ‖P₂ p x‖ ≤ 4 * k ^ 2 * 72 ^ k / ‖x‖ ^ 2 := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => 0, fun p => ⟨?_, D1.const _⟩, fun x _ => ⟨by simp [Levels.ladder], fun p => by simp⟩⟩
    have : (fun x : B => aeval (F x) (Levels.ladder ν a 0)) = fun _ => (1 : 𝔸) := by funext x; simp [Levels.ladder]
    rw [this]; exact D1.const _
  | succ k ih =>
    obtain ⟨P₁, P₂, h1, h2⟩ := ih fun j hj => ha j (hj.trans (Nat.lt_succ_self k))
    have hF : D2 (fun x => F x - algebraMap ℝ 𝔸 (a + 2 * k * ν)) T₁ T₂ := fun p => ⟨fun x hx => ((hT p).1 x hx).sub_const _, (hT p).2⟩
    have e1 : (fun x => aeval (F x) (Levels.ladder ν a (k + 1))) = fun x => ContinuousLinearMap.mul ℝ 𝔸 (aeval (F x) (Levels.ladder ν a k)) (F x - algebraMap ℝ 𝔸 (a + 2 * k * ν)) := by
      funext x; rw [Levels.ladder_last, map_mul, map_sub, aeval_X, aeval_C]; rfl
    rw [e1]
    refine ⟨_, _, h1.bilin (ContinuousLinearMap.mul ℝ 𝔸) hF, fun x hx => ?_⟩
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨p0, pp⟩ := h2 x hx
    obtain ⟨t0, tp⟩ := hb x hx
    have f0 : ‖F x - algebraMap ℝ 𝔸 (a + 2 * k * ν)‖ ≤ 72 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_algebraMap', Real.norm_eq_abs]
      linarith [ha k (Nat.lt_succ_self k)]
    have e2 := congrFun e1 x
    change aeval (F x) (Levels.ladder ν a (k + 1)) = ContinuousLinearMap.mul ℝ 𝔸 (aeval (F x) (Levels.ladder ν a k)) (F x - algebraMap ℝ 𝔸 (a + 2 * k * ν)) at e2
    refine ⟨?_, fun p => ?_⟩
    · rw [e2]
      refine (norm_mul_le _ _).trans ?_
      rw [pow_succ]; gcongr
    · obtain ⟨p1, p2⟩ := pp p
      obtain ⟨t1, t2⟩ := tp p
      simp only [ContinuousLinearMap.mul_apply']
      constructor
      · refine (norm_add_le _ _).trans ?_
        calc _ ≤ (k * 72 ^ k / ‖x‖) * 72 + 72 ^ k * (72 / ‖x‖) := by
              refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_) <;> gcongr
          _ = _ := by push_cast; rw [pow_succ]; ring
      · refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc _ ≤ (4 * k ^ 2 * 72 ^ k / ‖x‖ ^ 2) * 72 + 2 * ((k * 72 ^ k / ‖x‖) * (72 / ‖x‖)) + 72 ^ k * (288 / ‖x‖ ^ 2) := by
              refine add_le_add (add_le_add ((norm_mul_le _ _).trans ?_) (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by norm_num))) ((norm_mul_le _ _).trans ?_) <;> gcongr
          _ = (4 * k ^ 2 + 2 * k + 4) * 72 ^ (k + 1) / ‖x‖ ^ 2 := by rw [pow_succ]; field_simp; ring
          _ ≤ _ := by
              push_cast
              gcongr
              nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem level_abs {j : ℕ} (hj : j < 16) : |-((16 : ℕ) * μ) + 2 * μ + 2 * j * μ| ≤ 12 := by
  have h1 : μ ≤ 3 / 4 := by nlinarith [μ_sq, μ_pos]
  have h2 : (j : ℝ) ≤ 15 := by exact_mod_cast Nat.lt_succ_iff.mp hj
  have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h4 := μ_pos
  rw [abs_le]; push_cast; constructor <;> nlinarith

/-- The size of the filtered vector. -/
def size (s : ℝ) : ℝ := Levels.normal μ 16 * 72 ^ 16 * s

/-- **The filtered vector and its derivatives.** -/
theorem filtered_calc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {f : B → E →L[ℝ] E} {A : Fin 9 × Fin 3 → E →L[ℝ] E} (hf : ∀ x, f x = ∑ p, x p • A p) (hb : ∀ x, ‖f x‖ ≤ 60 * ‖x‖) (hA : ∀ p, ‖A p‖ ≤ 12) (s : E) :
    ∃ Z₁ Z₂ : Fin 9 × Fin 3 → B → E, D2 (fun x => aeval (T f x) (Levels.filter μ 16) s) Z₁ Z₂ ∧
      ∀ x ≠ 0, ‖aeval (T f x) (Levels.filter μ 16) s‖ ≤ size ‖s‖ ∧ ∀ p, ‖Z₁ p x‖ ≤ 16 * size ‖s‖ / ‖x‖ ∧ ‖Z₂ p x‖ ≤ 1024 * size ‖s‖ / ‖x‖ ^ 2 := by
  obtain ⟨T₁, T₂, h1, h2⟩ := T_calc hf hb hA
  obtain ⟨P₁, P₂, h3, h4⟩ := ladder_calc h1 h2 (ν := μ) (a := -((16 : ℕ) * μ) + 2 * μ) 16 fun j hj => level_abs hj
  let β : (E →L[ℝ] E) →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip.comp (ContinuousLinearMap.apply ℝ E s)
  let c : ℝ := (∏ j ∈ range 16, (-(2 * (j + 1 : ℝ) * μ)))⁻¹
  have hc : D2 (fun _ : B => c) (fun _ _ => 0) (fun _ _ => 0) := fun p => ⟨D1.const _, D1.const _⟩
  have hβ : ∀ (S : E →L[ℝ] E) (t : ℝ), β S t = t • S s := fun _ _ => rfl
  have e1 : (fun x => aeval (T f x) (Levels.filter μ 16) s) = fun x => β (aeval (T f x) (Levels.ladder μ (-((16 : ℕ) * μ) + 2 * μ) 16)) c := by
    funext x
    unfold Levels.filter
    rw [map_mul, aeval_C, hβ, ← Algebra.smul_def, _root_.smul_apply]
  have hc1 : ‖c‖ = Levels.normal μ 16 := Real.norm_eq_abs c
  have hn : 0 ≤ Levels.normal μ 16 := abs_nonneg _
  have key : ∀ (S : E →L[ℝ] E) (b : ℝ), ‖S‖ ≤ b → ‖c • S s‖ ≤ Levels.normal μ 16 * b * ‖s‖ := fun S b hS => by
    rw [norm_smul, hc1, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((S.le_opNorm s).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))) hn
  rw [e1]
  refine ⟨_, _, h3.bilin β hc, fun x hx => ?_⟩
  obtain ⟨p0, pp⟩ := h4 x hx
  have e2 := congrFun e1 x
  change aeval (T f x) (Levels.filter μ 16) s = _ at e2
  refine ⟨?_, fun p => ?_⟩
  · rw [e2, hβ]; exact key _ _ p0
  · obtain ⟨p1, p2⟩ := pp p
    simp only [hβ, zero_smul, smul_zero, add_zero]
    unfold size
    refine ⟨(key _ _ p1).trans (le_of_eq ?_), (key _ _ p2).trans (le_of_eq ?_)⟩ <;> · push_cast; ring

#print axioms T_calc
#print axioms ladder_calc
#print axioms filtered_calc
end
end FCP.FilterCalc
