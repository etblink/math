import BFSSFixed52GaussianVolume
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! FIXED52 kinetic bridge, part 1 (owner option B): the gradient of the averaged Gaussian profile
in the local chain's coordinates.

For `averaged a b x = ∫ exp(−profile a b n x / 2) d law(n)`:

* `profile_hasFDerivAt`: `profile a b n` has derivative `profD a b n x`;
* `averaged_hasFDerivAt`: `averaged a b` has derivative `∫ e_n(x) · (−½ profD a b n x) d law(n)`
  (differentiation under a compact parameter integral);
* `profD_single`: `profD a b n x (e_{(i,j)}) = 2 (a x_{ij} − (a − b) n_j Σ_k n_k x_{ik})`, that is,
  `∂_{(i,j)} averaged = −∫ e_n (x A_n)_{ij}` with `A_n = a I − (a − b) n nᵀ`.

This replays, on the local `averaged`, the derivative proved natively in the CI-qualified BM gate
(`diagnostics.Fixed52ExchangeChunks.GaussianDerivative`); that module lies in the BL closure and is
not importable locally. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52ProfileGradient

noncomputable section

open MeasureTheory Metric Filter Set
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume
open scoped Topology

abbrev D := Boson →L[ℝ] ℝ

def coord (i : Fin 9) (j : Color) : D := EuclideanSpace.proj (𝕜 := ℝ) (i, j)

def direction (n : Axis) (i : Fin 9) : D := ∑ j : Color, n.val j • coord i j

theorem coord_apply (i : Fin 9) (j : Color) (x : Boson) : coord i j x = x (i, j) := rfl

theorem direction_apply (n : Axis) (i : Fin 9) (x : Boson) :
    direction n i x = ∑ j : Color, n.val j * x (i, j) := by
  simp only [direction, sum_apply, smul_apply, smul_eq_mul, coord_apply]

def squareD (L : D) (x : Boson) : D := (2 * L x) • L

theorem square_hasFDerivAt (L : D) (x : Boson) :
    HasFDerivAt (fun y => (L y) ^ 2) (squareD L x) x := by
  simpa [squareD, two_mul] using (L.hasFDerivAt (x := x)).pow 2

/-- The derivative of the profile quadratic. -/
def profD (a b : ℝ) (n : Axis) (x : Boson) : D :=
  a • (∑ i : Fin 9, ∑ j : Color, squareD (coord i j) x) -
    (a - b) • (∑ i : Fin 9, squareD (direction n i) x)

theorem profile_hasFDerivAt (a b : ℝ) (n : Axis) (x : Boson) :
    HasFDerivAt (profile a b n) (profD a b n x) x := by
  have hS : HasFDerivAt (fun y : Boson => ∑ i : Fin 9, ∑ j : Color, (coord i j y) ^ 2)
      (∑ i : Fin 9, ∑ j : Color, squareD (coord i j) x) x :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => square_hasFDerivAt (coord i j) x
  have hP : HasFDerivAt (fun y : Boson => ∑ i : Fin 9, (direction n i y) ^ 2)
      (∑ i : Fin 9, squareD (direction n i) x) x :=
    HasFDerivAt.fun_sum fun i _ => square_hasFDerivAt (direction n i) x
  have h := (hS.const_mul a).sub (hP.const_mul (a - b))
  have he : profile a b n = (fun y : Boson => a * ∑ i : Fin 9, ∑ j : Color, (coord i j y) ^ 2) -
      fun y : Boson => (a - b) * ∑ i : Fin 9, (direction n i y) ^ 2 := by
    funext y
    simp only [profile, coord_apply, direction_apply, Pi.sub_apply]
  rw [he]
  exact h

theorem profD_continuous (a b : ℝ) :
    Continuous (fun z : Boson × Axis => profD a b z.2 z.1) := by
  unfold profD squareD direction
  fun_prop

theorem profD_apply (a b : ℝ) (n : Axis) (x v : Boson) :
    profD a b n x v = 2 * (a * ∑ i : Fin 9, ∑ j : Color, x (i, j) * v (i, j) -
      (a - b) * ∑ i : Fin 9, (∑ k : Color, n.val k * x (i, k)) * (∑ k : Color, n.val k * v (i, k))) := by
  simp only [profD, squareD, sub_apply, smul_apply, sum_apply, smul_eq_mul, coord_apply,
    direction_apply]
  have h1 : (∑ i : Fin 9, ∑ j : Color, 2 * x (i, j) * v (i, j)) =
      2 * ∑ i : Fin 9, ∑ j : Color, x (i, j) * v (i, j) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have h2 : (∑ i : Fin 9, 2 * (∑ k : Color, n.val k * x (i, k)) * (∑ k : Color, n.val k * v (i, k))) =
      2 * ∑ i : Fin 9, (∑ k : Color, n.val k * x (i, k)) * (∑ k : Color, n.val k * v (i, k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [h1, h2]
  ring

theorem profD_single (a b : ℝ) (n : Axis) (x : Boson) (i : Fin 9) (j : Color) :
    profD a b n x (EuclideanSpace.single (i, j) 1) =
      2 * (a * x (i, j) - (a - b) * n.val j * ∑ k : Color, n.val k * x (i, k)) := by
  rw [profD_apply]
  have hs (i' : Fin 9) (j' : Color) :
      (EuclideanSpace.single (i, j) (1 : ℝ)) (i', j') = if i' = i ∧ j' = j then 1 else 0 := by
    rw [PiLp.single_apply]
    simp only [Prod.mk.injEq]
  simp only [hs, mul_ite, mul_one, mul_zero]
  have h1 : (∑ i' : Fin 9, ∑ j' : Color, if i' = i ∧ j' = j then x (i', j') else 0) = x (i, j) := by
    rw [Finset.sum_eq_single i (fun i' _ h => by simp [h]) (by simp)]
    simp
  have h2 : (∑ i' : Fin 9, (∑ k : Color, n.val k * x (i', k)) *
      ∑ k : Color, (if i' = i ∧ k = j then n.val k else 0)) =
      (∑ k : Color, n.val k * x (i, k)) * n.val j := by
    rw [Finset.sum_eq_single i (fun i' _ h => by simp [h]) (by simp)]
    simp
  rw [h1, h2]
  ring

/-- The profile integrand and its derivative. -/
def integrand (a b : ℝ) (x : Boson) (n : Axis) : ℝ := Real.exp (-profile a b n x / 2)

def integrandD (a b : ℝ) (x : Boson) (n : Axis) : D :=
  integrand a b x n • ((-(1 / 2 : ℝ)) • profD a b n x)

theorem integrand_hasFDerivAt (a b : ℝ) (x : Boson) (n : Axis) :
    HasFDerivAt (fun y => integrand a b y n) (integrandD a b x n) x := by
  have h := ((profile_hasFDerivAt a b n x).const_smul (-(1 / 2 : ℝ))).exp
  have he (y : Boson) : -(1 / 2 : ℝ) • profile a b n y = -profile a b n y / 2 := by
    rw [smul_eq_mul]
    ring
  simpa only [Pi.smul_apply, he, integrand, integrandD] using h

theorem profile_continuous (a b : ℝ) : Continuous (fun z : Boson × Axis => profile a b z.2 z.1) := by
  unfold profile
  fun_prop

theorem integrand_continuous (a b : ℝ) :
    Continuous (fun z : Boson × Axis => integrand a b z.1 z.2) := by
  unfold integrand
  exact Real.continuous_exp.comp (((profile_continuous a b).neg).div_const 2)

theorem integrandD_continuous (a b : ℝ) :
    Continuous (fun z : Boson × Axis => integrandD a b z.1 z.2) :=
  (integrand_continuous a b).smul ((profD_continuous a b).const_smul (-(1 / 2 : ℝ)))

/-- Compact parameter differentiation. -/
theorem compact_average_hasFDerivAt {H S : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    (F : H → S → ℝ) (F' : H → S → H →L[ℝ] ℝ)
    (hF : Continuous (fun z : H × S => F z.1 z.2))
    (hD : Continuous (fun z : H × S => F' z.1 z.2))
    (hdiff : ∀ x n, HasFDerivAt (fun y => F y n) (F' x n) x) (x : H) :
    HasFDerivAt (fun y => ∫ n, F y n ∂μ) (∫ n, F' x n ∂μ) x := by
  have hk : IsCompact (closedBall x 1 ×ˢ (univ : Set S)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨C, hC⟩ := hk.bddAbove_image hD.norm.continuousOn
  have hcont (y : H) : Continuous (F y) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hdcont : Continuous (F' x) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hb : ∀ᵐ n ∂μ, ∀ y ∈ ball x 1, ‖F' y n‖ ≤ C :=
    Eventually.of_forall fun n y hy =>
      hC (mem_image_of_mem _ (show (y, n) ∈ closedBall x 1 ×ˢ (univ : Set S) from
        ⟨ball_subset_closedBall hy, mem_univ n⟩))
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun y => (hcont y).aestronglyMeasurable
  have hint : Integrable (F x) μ :=
    (hcont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff' : ∀ᵐ n ∂μ, ∀ y ∈ ball x 1, HasFDerivAt (fun z => F z n) (F' y n) y :=
    Eventually.of_forall fun n y _ => hdiff y n
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := F) (F' := F') (bound := fun _ => C)
    (ball_mem_nhds x (by norm_num)) hmeas hint hdcont.aestronglyMeasurable hb
    (integrable_const C) hdiff'

/-- The derivative of the averaged profile. -/
def averagedD (a b : ℝ) (x : Boson) : D := ∫ n, integrandD a b x n ∂law

theorem averaged_hasFDerivAt (a b : ℝ) (x : Boson) :
    HasFDerivAt (averaged a b) (averagedD a b x) x := by
  change HasFDerivAt (fun y : Boson => ∫ n, integrand a b y n ∂law) _ x
  exact compact_average_hasFDerivAt law (integrand a b) (integrandD a b)
    (integrand_continuous a b) (integrandD_continuous a b) (integrand_hasFDerivAt a b) x

/-- Directional derivatives of the averaged profile, as sphere integrals. -/
theorem averagedD_apply (a b : ℝ) (x v : Boson) :
    averagedD a b x v = ∫ n, integrand a b x n * (-(1 / 2 : ℝ) * profD a b n x v) ∂law := by
  have hI : Integrable (fun n => integrandD a b x n) law :=
    ((integrandD_continuous a b).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [averagedD, ContinuousLinearMap.integral_apply hI]
  simp only [integrandD, smul_apply, smul_eq_mul]

/-- The coordinate derivatives: `∂_{(i,j)} averaged a b x = −∫ e_n (a x_{ij} − (a−b) n_j (n · x_i))`. -/
theorem averagedD_single (a b : ℝ) (x : Boson) (i : Fin 9) (j : Color) :
    averagedD a b x (EuclideanSpace.single (i, j) 1) =
      ∫ n, -(integrand a b x n * (a * x (i, j) - (a - b) * n.val j *
        ∑ k : Color, n.val k * x (i, k))) ∂law := by
  rw [averagedD_apply]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  simp only [profD_single]
  ring

end

#print axioms averaged_hasFDerivAt
#print axioms averagedD_single

end FCP.BFSSFixed52ProfileGradient
