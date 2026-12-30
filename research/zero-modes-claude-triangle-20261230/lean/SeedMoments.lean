import PointPowers
import InvariantPowers
import LowRecords

/-! LOCAL CANDIDATE, not qualified. The even moments of the literal field on the literal seed, all degrees.

`mu q x = ‖Y(x)^q s‖²` with `Y^q s = originalTrialCore … .S q`. With `s = ‖x‖²`, `u = invariantU`, `v = detG`:
* `mass_odd`: `Re ⟪Y^m s, Y^n s⟫ = 0` if `m + n` is odd;  `mass_even`: it is `mu ((m+n)/2)` otherwise;
* `mu_form`: `mu q` is a real combination of `s^a u^b v^c`, `a + 2b + 3c = q`;
* `mu_point`: `mu q (X₀,X₁,X₂) = 2^q · total / 8072064` at an integer point with entries at `(8,0), (7,1), (0,2)`. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.SeedMoments
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.ColourSpin
open FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.PointPowers FCP.TriangleGauge FCP.SeedTensor

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Entries `X` at `(8,0)`, `(7,1)`, `(0,2)`. -/
def lit (X : Fin 3 → ℝ) : Pt := fun p => if p.1 = sp p.2 then X p.2 else 0

theorem Fd_lit (T : Idx → V →L[ℂ] V) (X : Fin 3 → ℝ) (w : V) : Fd T (lit X) w = FCP.PointPowers.comb (fun x => KC T (sp x, x)) X w := by
  unfold Fd FCP.PointPowers.comb lit
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (sp a) (fun i _ h => by dsimp only; rw [ite_eq_right h, zero_smul]) (fun h => absurd (mem_univ _) h)]
  dsimp only; rw [ite_eq_left rfl]
theorem comb_congr {A B : Fin 3 → V →L[ℂ] V} (h : ∀ x w, A x w = B x w) (X : Fin 3 → ℝ) (w : V) : FCP.PointPowers.comb A X w = FCP.PointPowers.comb B X w := by
  unfold FCP.PointPowers.comb; simp only [h]
theorem Fd_smul (T : Idx → V →L[ℂ] V) (x : Pt) (r : ℝ) (w : V) : Fd T x (r • w) = r • Fd T x w := by
  rw [Fd_H, Fd_H, H_smul]
theorem yv_Fd (T : Idx → V →L[ℂ] V) (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) (w : V) : yv T x w = (1 / Real.sqrt 2) • Fd T x.ofLp w := rfl
theorem yv_pow (T : Idx → V →L[ℂ] V) (v : V) (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) (n : ℕ) : (yv T x)^[n] v = (1 / Real.sqrt 2) ^ n • up T v x.ofLp n := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, yv_Fd, Fd_smul, smul_smul, up_succ, pow_succ, mul_comm]
theorem half_pow (q : ℕ) : (1 / Real.sqrt 2) ^ (2 * q) = (1 / 2) ^ q := by
  rw [pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
theorem rp_scale (T : Idx → V →L[ℂ] V) (v : V) (x : Pt) (m n : ℕ) (r : ℝ) : rp (r ^ m • up T v x m) (r ^ n • up T v x n) = r ^ (m + n) * mom T v m n x := by
  rw [rp_smul_left, rp_smul_right, ← mul_assoc, ← pow_add]; rfl
theorem iter_congr {f g : V → V} (h : ∀ w, f w = g w) (n : ℕ) (w : V) : f^[n] w = g^[n] w := by rw [show f = g from funext h]
end Generic

/-- The pure-seed cores are powers of the field. -/
theorem core_up (n : ℕ) (x : Boson 2) : originalTrialCore MP s₀ .S n x = (1 / Real.sqrt 2) ^ n • up th s₀ x.ofLp n := by
  rw [← yv_pow]
  induction n with
  | zero => rw [← FieldPowers.pow_eq, pow_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, ← FieldPowers.pow_eq, ← FieldPowers.pow_eq, pow_succ', mul_apply_eq_comp, FCP.LowRecords.Y_literal]

/-- `‖Y(x)^q s‖²`. -/
def mu (q : ℕ) (x : Boson 2) : ℝ := ‖originalTrialCore MP s₀ .S q x‖ ^ 2

theorem mass_mom (m n : ℕ) (x : Boson 2) : rp (originalTrialCore MP s₀ .S m x) (originalTrialCore MP s₀ .S n x) = (1 / Real.sqrt 2) ^ (m + n) * mom th s₀ m n x.ofLp := by
  rw [core_up, core_up, rp_scale]
theorem mu_up (q : ℕ) (x : Boson 2) : mu q x = (1 / 2) ^ q * ‖up th s₀ x.ofLp q‖ ^ 2 := by
  unfold mu
  rw [← rp_self, mass_mom, ← two_mul, half_pow]
  unfold mom; rw [rp_self]

/-- **Opposite parities are orthogonal.** -/
theorem mass_odd {m n : ℕ} (h : ¬ Even (m + n)) (x : Boson 2) : rp (originalTrialCore MP s₀ .S m x) (originalTrialCore MP s₀ .S n x) = 0 := by
  rw [mass_mom, mom_odd maj₀ seed_S seed_C h, mul_zero]
/-- **Equal parity: only the total degree matters.** -/
theorem mass_even {m n q : ℕ} (h : m + n = 2 * q) (x : Boson 2) : rp (originalTrialCore MP s₀ .S m x) (originalTrialCore MP s₀ .S n x) = mu q x := by
  rw [mass_mom, mu_up, h, half_pow]
  rcases le_total q m with a | a
  · rw [(mom_diag (q := q) maj₀ s₀ x.ofLp (m - q) m n (by omega) (by omega)).1]
  · rw [(mom_diag (q := q) maj₀ s₀ x.ofLp (n - q) n m (by omega) (by omega)).2]

theorem det_vv (x : Boson 2) : detG x = vv x.ofLp := by
  unfold detG; rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  change dot (cl x.ofLp 0) (cl x.ofLp 0) * dot (cl x.ofLp 1) (cl x.ofLp 1) * dot (cl x.ofLp 2) (cl x.ofLp 2) - dot (cl x.ofLp 0) (cl x.ofLp 0) * dot (cl x.ofLp 1) (cl x.ofLp 2) * dot (cl x.ofLp 2) (cl x.ofLp 1) -
    dot (cl x.ofLp 0) (cl x.ofLp 1) * dot (cl x.ofLp 1) (cl x.ofLp 0) * dot (cl x.ofLp 2) (cl x.ofLp 2) + dot (cl x.ofLp 0) (cl x.ofLp 1) * dot (cl x.ofLp 1) (cl x.ofLp 2) * dot (cl x.ofLp 2) (cl x.ofLp 0) +
    dot (cl x.ofLp 0) (cl x.ofLp 2) * dot (cl x.ofLp 1) (cl x.ofLp 0) * dot (cl x.ofLp 2) (cl x.ofLp 1) - dot (cl x.ofLp 0) (cl x.ofLp 2) * dot (cl x.ofLp 1) (cl x.ofLp 1) * dot (cl x.ofLp 2) (cl x.ofLp 0) = _
  rw [dot_comm (cl x.ofLp 1) (cl x.ofLp 0), dot_comm (cl x.ofLp 2) (cl x.ofLp 0), dot_comm (cl x.ofLp 2) (cl x.ofLp 1)]
  unfold vv V3; ring
theorem ss_norm (x : Boson 2) : ss x.ofLp = ‖x‖ ^ 2 := by
  rw [← sum_sq x]; unfold ss; simp only [pow_two]; rfl

/-- The monomial of the frozen records. -/
def emon (t : ℕ × ℕ × ℕ) (x : Boson 2) : ℝ := (‖x‖ ^ 2) ^ t.1 * invariantU (trialCoordinates x) ^ t.2.1 * detG x ^ t.2.2

/-- **Shape of the moments**, every degree. -/
theorem mu_form (q : ℕ) : ∃ c : ℕ × ℕ × ℕ → ℝ, ∀ x, mu q x = ∑ t ∈ idx q, c t * emon t x := by
  obtain ⟨c, h⟩ := mom_even maj₀ seed_S seed_C (m := q) (n := q) (q := q) (two_mul q).symm
  refine ⟨fun t => (1 / 2) ^ q * c t, fun x => ?_⟩
  have e : ‖up th s₀ x.ofLp q‖ ^ 2 = mom th s₀ q q x.ofLp := (rp_self _).symm
  rw [mu_up, e, h, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  unfold emon; rw [det_vv, ← ss_norm]
  change _ = (1 / 2) ^ q * c t * (ss x.ofLp ^ t.1 * uu x.ofLp ^ t.2.1 * vv x.ofLp ^ t.2.2)
  ring

/-! ### Integer points -/
/-- The point with entries `X`. -/
def pt (X : Fin 3 → ℤ) : Boson 2 := WithLp.toLp 2 (lit fun x => (X x : ℝ))

theorem pt_coe (X : Fin 3 → ℤ) : (pt X).ofLp = lit fun x => (X x : ℝ) := rfl

theorem Fd_field (X : Fin 3 → ℝ) (w : Fermion 2) : Fd th (lit X) w = fieldK X w := by
  rw [Fd_lit]
  exact comb_congr (fun x w => (FCP.LowRecords.KC_Kv th (sp x, x) w).trans (K_literal x (sp x) w).symm) X w

theorem mu_point (X : Fin 3 → ℤ) (q : ℕ) :
    mu q (pt X) = 2 ^ q * (total fun r => FCP.TensorTree.nrm ((FCP.TensorTree.hop (X 0) (X 1) (X 2) (rp r).1)^[q] (rp r).2) : ℤ) / 8072064 := by
  have e : up th s₀ (lit fun x => (X x : ℝ)) q = (fieldK fun x => (X x : ℝ))^[q] s₀ := by
    unfold up; exact iter_congr (f := Fd th (lit fun x => (X x : ℝ))) (g := fieldK fun x => (X x : ℝ)) (fun w => Fd_field _ w) q s₀
  rw [mu_up, pt_coe, e, moment, ← mul_div_assoc, ← mul_assoc, ← mul_pow]; norm_num

theorem dot_lit (X : Fin 3 → ℝ) (a b : Fin 3) : dot (cl (lit X) a) (cl (lit X) b) = if a = b then X a ^ 2 else 0 := by
  have inj : ∀ a b : Fin 3, sp a = sp b → a = b := by decide
  unfold dot cl lit
  rw [sum_eq_single (sp a) (fun i _ h => by dsimp only; rw [ite_eq_right h, zero_mul]) (fun h => absurd (mem_univ _) h)]
  dsimp only; rw [ite_eq_left rfl]
  by_cases h : a = b
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, sq]
  · rw [ite_eq_right fun e => h (inj a b e), ite_eq_right h, mul_zero]

/-- The scalars at an integer point. -/
theorem emon_pt (X : Fin 3 → ℤ) (t : ℕ × ℕ × ℕ) : emon t (pt X) =
    (((X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) ^ t.1 * (X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2) ^ t.2.1 * (X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2) ^ t.2.2 : ℤ) : ℝ) := by
  have h1 : ‖pt X‖ ^ 2 = (X 0 : ℝ) ^ 2 + (X 1 : ℝ) ^ 2 + (X 2 : ℝ) ^ 2 := by
    rw [← ss_norm, pt_coe, ss_eq]; simp only [dot_lit, ite_true]
  have n01 : ((0 : Fin 3) = 1) = False := by simp
  have n02 : ((0 : Fin 3) = 2) = False := by simp
  have n12 : ((1 : Fin 3) = 2) = False := by simp
  have h2 : invariantU (trialCoordinates (pt X)) = (X 0 : ℝ) ^ 2 * (X 1 : ℝ) ^ 2 + (X 0 : ℝ) ^ 2 * (X 2 : ℝ) ^ 2 + (X 1 : ℝ) ^ 2 * (X 2 : ℝ) ^ 2 := by
    have : invariantU (trialCoordinates (pt X)) = uu (lit fun x => (X x : ℝ)) := rfl
    rw [this, uu_eq]; simp only [dot_lit, n01, n02, n12, ite_true, ite_false]; ring
  have h3 : detG (pt X) = (X 0 : ℝ) ^ 2 * (X 1 : ℝ) ^ 2 * (X 2 : ℝ) ^ 2 := by
    rw [det_vv, pt_coe]; unfold vv V3; simp only [dot_lit, n01, n02, n12, ite_true, ite_false]; ring
  unfold emon; rw [h1, h2, h3]; push_cast; ring

#print axioms mass_odd
#print axioms mass_even
#print axioms mu_form
#print axioms mu_point

end
end FCP.SeedMoments
