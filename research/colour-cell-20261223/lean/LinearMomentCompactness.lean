import OAI.MathematicalPhysics.BFSS.FormCompactness

/-! LOCAL CANDIDATE, not qualified. Compactness from any confining weight.

The upstream `core_moment_totallyBounded` / `weightedClosure_totallyBounded` need a quadratic moment
(`c ‖x‖² ≤ w x ²`). The sector bounds only control `∫ ‖x‖ ‖f‖²`. Here the weight need only tend to infinity:
`∀ M, ∃ R, ∀ x, R ≤ ‖x‖ → M ≤ w x ^ 2`. Local Rellich compactness is reused unchanged.
`linear_moment_totallyBounded` is the case `w x ² = ‖x‖`. No sector, form or operator statement. -/
set_option autoImplicit false

namespace FCP.LinearMomentCompactness
noncomputable section
open OAI OAI.BFSSSliceSobolev MeasureTheory Set Filter Topology
open scoped NNReal
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
local notation "X" => EuclideanSpace ℝ ι

/-- A weight that tends to infinity. -/
def Confining (w : X → ℝ) : Prop := ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x : X, R ≤ ‖x‖ → M ≤ w x ^ 2

omit [CompleteSpace F] [FiniteDimensional ℝ F] in
/-- Cutting off at radius `R` costs at most the weighted moment divided by the weight there. -/
theorem bump_error (φ : ContDiffBump (0 : X)) (w : X → ℝ) (hw : Continuous w) (M : ℝ) (hM : 0 ≤ M)
    (hφ : ∀ x : X, φ.rIn ≤ ‖x‖ → M ≤ w x ^ 2) (f : X → F) (hf : Continuous f) (hF : HasCompactSupport f) :
    M * dist (BFSSRellich.compactLp f hf hF)
      (BFSSRellich.compactLp (fun x => φ x • f x) (φ.continuous.smul hf) hF.smul_left) ^ 2 ≤
      ∫ x, w x ^ 2 * ‖f x‖ ^ 2 := by
  rw [BFSSRellich.compactLp_dist_square, ← integral_const_mul]
  have hi := BFSSNormalMeasure.square_integrable (μ := volume) _ (hf.sub (φ.continuous.smul hf))
    (hF.sub hF.smul_left)
  have hg : Integrable (fun x => w x ^ 2 * ‖f x‖ ^ 2) :=
    ((hw.pow 2).mul (hf.norm.pow 2)).integrable_of_hasCompactSupport
      (BFSSNormalMeasure.square_compact f hF).mul_left
  apply integral_mono (hi.const_mul _) hg
  intro x
  change M * ‖f x - φ x • f x‖ ^ 2 ≤ w x ^ 2 * ‖f x‖ ^ 2
  by_cases hx : ‖x‖ ≤ φ.rIn
  · have heq := φ.one_of_mem_closedBall (by simpa using hx)
    simp only [heq, one_smul, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · have he : f x - φ x • f x = (1 - φ x) • f x := by rw [sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr φ.le_one), mul_pow]
    have hs : (1 - φ x) ^ 2 ≤ 1 := by nlinarith [φ.nonneg (x := x), φ.le_one (x := x)]
    calc M * ((1 - φ x) ^ 2 * ‖f x‖ ^ 2) ≤ M * ‖f x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖f x‖]) hM
      _ ≤ _ := mul_le_mul_of_nonneg_right (hφ x (le_of_not_ge hx)) (sq_nonneg _)

local notation "μ" => (volume : Measure X)
local notation "e" => (EuclideanSpace.basisFun ι ℝ)

omit [CompleteSpace F] in
/-- Bounded gradient, mass and confining moment on the smooth core give a totally bounded set in `L²`. -/
theorem core_confining_totallyBounded {J : Type*} (w : X → ℝ) (hw : Continuous w) (hc : Confining w)
    (f : J → Core (E := X) (F := F)) (A B C : ℝ≥0)
    (hA : ∀ n, ‖gradient μ e (f n)‖ ≤ A)
    (hB : ∀ n, ‖toL2 μ (f n)‖ ≤ B)
    (hC : ∀ n, (∫ x : X, w x ^ 2 * ‖f n x‖ ^ 2) ≤ (C : ℝ) ^ 2) :
    TotallyBounded (range (fun n => toL2 μ (f n))) := by
  classical
  let D : ℝ≥0 := (Fintype.card ι + 1) * A
  have hder (n : J) : (∫ x : X, ‖fderiv ℝ (f n : X → F) x‖ ^ 2) ≤ (D : ℝ) ^ 2 := by
    calc
      _ ≤ ∫ x : X, (Fintype.card ι : ℝ) * ∑ j, ‖fderiv ℝ (f n : X → F) x (e j)‖ ^ 2 := by
        apply integral_mono (op_derivative_sq_integrable μ (f n))
          ((integrable_finsetSum _ (fun j _ => derivative_sq_integrable μ (f n) (e j))).const_mul _)
        intro x
        simpa only [EuclideanSpace.basisFun_apply] using
          BFSSRellich.opNorm_sq_le_coordinate_sum (ι := ι) (fderiv ℝ (f n : X → F) x)
      _ = (Fintype.card ι : ℝ) * ‖gradient μ e (f n)‖ ^ 2 := by rw [integral_const_mul, gradient_norm_sq]
      _ ≤ (Fintype.card ι : ℝ) * (A : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hA n) 2) (by positivity)
      _ ≤ (D : ℝ) ^ 2 := by
        change (Fintype.card ι : ℝ) * (A : ℝ) ^ 2 ≤ (((Fintype.card ι : ℝ) + 1) * (A : ℝ)) ^ 2
        nlinarith [sq_nonneg ((Fintype.card ι : ℝ) * (A : ℝ)),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) (sq_nonneg (A : ℝ))]
  have hnorm (n : J) : (∫ x : X, ‖f n x‖ ^ 2) ≤ (B : ℝ) ^ 2 := by
    rw [← toL2_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB n) 2
  apply BFSSRellich.totallyBounded_of_uniform_approximation
  intro ε hε
  obtain ⟨R, hR, hwR⟩ := hc (((C : ℝ) ^ 2 + 1) / ε ^ 2)
  let φ : ContDiffBump (0 : X) := ⟨R, 2 * R, hR, by linarith⟩
  let ψ : ContDiffBump (0 : X) := ⟨2 * R, 4 * R, by linarith, by linarith⟩
  have hlocal : TotallyBounded (range (fun n =>
      BFSSRellich.localLp (K := Metric.closedBall (0 : X) φ.rOut) (f n) (f n).continuous)) := by
    apply BFSSRellich.localRellich_on ψ (fun _ hx => hx) (fun n => (f n : X → F))
      (fun n => (f n).contDiff.of_le (by simp)) D B
    · intro n
      exact (setIntegral_le_integral (op_derivative_sq_integrable μ (f n))
        (Eventually.of_forall (fun x => sq_nonneg _))).trans (hder n)
    · intro n
      exact (setIntegral_le_integral
        ((f n).continuous.norm.pow 2 |>.integrable_of_hasCompactSupport
          (norm_sq_compact (f n) (f n).hasCompactSupport))
        (Eventually.of_forall (fun x => sq_nonneg _))).trans (hnorm n)
  refine ⟨_, BFSSRellich.bump_family_totallyBounded φ (fun n => (f n : X → F)) (fun n => (f n).continuous)
    (fun n => (f n).hasCompactSupport) hlocal, fun n => ?_⟩
  have herr := (bump_error φ w hw _ (by positivity) hwR (f n) (f n).continuous (f n).hasCompactSupport).trans (hC n)
  have hd : dist (toL2 μ (f n)) (BFSSRellich.compactLp (fun x => φ x • f n x)
      (φ.continuous.smul (f n).continuous) (f n).hasCompactSupport.smul_left) ^ 2 < ε ^ 2 := by
    have h1 : 0 < (C : ℝ) ^ 2 + 1 := by positivity
    have h2 : 0 < ε ^ 2 := by positivity
    have h3 : ((C : ℝ) ^ 2 + 1) * dist (toL2 μ (f n)) (BFSSRellich.compactLp (fun x => φ x • f n x)
        (φ.continuous.smul (f n).continuous) (f n).hasCompactSupport.smul_left) ^ 2 ≤ (C : ℝ) ^ 2 * ε ^ 2 := by
      have := mul_le_mul_of_nonneg_right herr h2.le
      calc _ = ((C : ℝ) ^ 2 + 1) / ε ^ 2 * dist (toL2 μ (f n)) (BFSSRellich.compactLp (fun x => φ x • f n x)
            (φ.continuous.smul (f n).continuous) (f n).hasCompactSupport.smul_left) ^ 2 * ε ^ 2 := by
              field_simp
        _ ≤ _ := this
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) h1.le
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd

/-- The closed version, for limits of core tuples in the graph norm. -/
theorem closure_confining_totallyBounded (w : X → ℝ) (hw : Continuous w) (hc : Confining w)
    (u : ℕ → Lp F 2 μ) (v : ℕ → Gradient (F := F) μ (ι := ι)) (m : ℕ → Lp F 2 μ)
    (A B C : ℝ≥0) (hd : ∀ n, (u n, v n, m n) ∈ weightedClosure μ e w hw)
    (hA : ∀ n, ‖v n‖ ≤ A) (hB : ∀ n, ‖u n‖ ≤ B) (hC : ∀ n, ‖m n‖ ≤ C) :
    TotallyBounded (range u) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := one_div_pos.mpr (by positivity)
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    apply (div_le_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) n]
  choose f hfu hfv hfm using (fun n => weightedClosure_approx w hw (hd n) (hε n))
  have near {Y : Type _} [SeminormedAddCommGroup Y] (a b : Y) (D : ℝ≥0) (n : ℕ) (h : dist a b < ε n)
      (hD : ‖a‖ ≤ D) : ‖b‖ ≤ (D + 1 : ℝ≥0) := by
    have h1 : dist b a ≤ 1 := by rw [dist_comm]; exact h.le.trans (hε1 n)
    have := norm_le_norm_add_const_of_dist_le h1
    change _ ≤ (D : ℝ) + 1
    linarith
  have hmom (n : ℕ) : (∫ x : X, w x ^ 2 * ‖f n x‖ ^ 2) ≤ ((C + 1 : ℝ≥0) : ℝ) ^ 2 := by
    rw [← weightedToL2_norm_sq w hw (f n)]
    exact pow_le_pow_left₀ (norm_nonneg _) (near _ _ C n (hfm n) (hC n)) 2
  apply BFSSRellich.totallyBounded_asymptotic (fun n => toL2 μ (f n)) u
    (core_confining_totallyBounded w hw hc f (A + 1) (B + 1) (C + 1) (fun n => near _ _ A n (hfv n) (hA n))
      (fun n => near _ _ B n (hfu n) (hB n)) hmom)
  have hdist (n : ℕ) : dist (toL2 μ (f n)) (u n) ≤ ε n := by simpa only [dist_comm] using (hfu n).le
  exact squeeze_zero (fun n => dist_nonneg) hdist tendsto_one_div_add_atTop_nhds_zero_nat

theorem sqrt_norm_confining : Confining (fun x : X => Real.sqrt ‖x‖) := fun M =>
  ⟨max M 1, lt_max_of_lt_right one_pos, fun x hx => by
    rw [Real.sq_sqrt (norm_nonneg x)]; exact (le_max_left M 1).trans hx⟩

omit [CompleteSpace F] in
/-- **Linear moment.** Bounded `‖∇f‖`, `‖f‖` and `∫ ‖x‖ ‖f‖²` on the core suffice. -/
theorem linear_moment_totallyBounded {J : Type*} (f : J → Core (E := X) (F := F)) (A B C : ℝ≥0)
    (hA : ∀ n, ‖gradient μ e (f n)‖ ≤ A) (hB : ∀ n, ‖toL2 μ (f n)‖ ≤ B)
    (hC : ∀ n, (∫ x : X, ‖x‖ * ‖f n x‖ ^ 2) ≤ (C : ℝ) ^ 2) :
    TotallyBounded (range (fun n => toL2 μ (f n))) :=
  core_confining_totallyBounded (fun x : X => Real.sqrt ‖x‖) (Real.continuous_sqrt.comp continuous_norm)
    sqrt_norm_confining f A B C hA hB (fun n => by simpa only [Real.sq_sqrt (norm_nonneg _)] using hC n)

#print axioms core_confining_totallyBounded
#print axioms closure_confining_totallyBounded
#print axioms linear_moment_totallyBounded

end
end FCP.LinearMomentCompactness
