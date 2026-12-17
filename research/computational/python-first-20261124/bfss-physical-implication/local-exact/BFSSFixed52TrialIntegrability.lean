import diagnostics.Fixed52ExchangeChunks.PolynomialDerivative

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52TrialIntegrability
noncomputable section

open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSFixed52GaussianDerivative
open FCP.BFSSFixed52PolynomialDerivative MeasureTheory Filter
open scoped BigOperators

open private originalRow originalRow_norm_le literalSection integrable_radialGaussian
  gaussianProfile_nonneg invariantS_norm from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52HilbertMass

def radius (X : Boson 2) : ℝ := 1 + ‖X‖
def decay (X : Boson 2) : ℝ := Real.exp (-(29 / 40 : ℝ) * ‖X‖ ^ 2)

private theorem radius_one_le (X : Boson 2) : 1 ≤ radius X := by
  unfold radius
  linarith [norm_nonneg X]

private theorem radius_nonneg (X : Boson 2) : 0 ≤ radius X :=
  le_trans zero_le_one (radius_one_le X)

private theorem decay_nonneg (X : Boson 2) : 0 ≤ decay X := (Real.exp_pos _).le

private theorem radius_pow_le (X : Boson 2) (a b : ℕ) (h : a ≤ b) :
    radius X ^ a ≤ radius X ^ b :=
  by
    have hR := radius_one_le X
    gcongr

private theorem norm_pow_le_radius (X : Boson 2) (d : ℕ) :
    ‖X‖ ^ d ≤ radius X ^ d :=
  pow_le_pow_left₀ (norm_nonneg X) (by unfold radius; linarith) d

/-- A shifted radial power is bounded by a constant times two ordinary radial powers. -/
theorem shifted_power_bound (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
  by_cases h : x ≤ 1
  · have h1 : (1 + x) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have h2 : (2 : ℝ) ^ k * 1 ≤ 2 ^ k * (1 + x ^ k) :=
      mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hx k]) (by positivity)
    rw [mul_one] at h2
    exact h1.trans h2
  · have h1 : (1 + x) ^ k ≤ (2 * x) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith [le_of_not_ge h]) k
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- The existing exact radial Gaussian integral controls every shifted polynomial envelope. -/
theorem memLp_of_gaussian_envelope {V : Type*} [NormedAddCommGroup V]
    (f : Boson 2 → V) (hf : AEStronglyMeasurable f volume)
    (C : ℝ) (_hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ X, ‖f X‖ ≤ C * radius X ^ d * decay X) :
    MemLp f 2 (volume : Measure (Boson 2)) := by
  let e (X : Boson 2) := Real.exp (-(29 / 20 : ℝ) * ‖X‖ ^ 2)
  have h0 : Integrable e (volume : Measure (Boson 2)) := by
    simpa only [e, Nat.mul_zero, pow_zero, one_mul] using integrable_radialGaussian 0
  have h1 : Integrable (fun X : Boson 2 => ‖X‖ ^ (2*d) * e X) volume :=
    integrable_radialGaussian d
  let K := C ^ 2 * (2 : ℝ) ^ (2*d)
  have hi : Integrable (fun X : Boson 2 => K * (e X + ‖X‖ ^ (2*d) * e X)) volume :=
    (h0.add h1).const_mul K
  apply (memLp_two_iff_integrable_sq_norm hf).2
  refine hi.mono' (hf.norm.pow 2) (Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hb X) 2
  have hdec : decay X ^ 2 = e X := by
    have he : (2 : ℝ) * (-(29 / 40 : ℝ) * ‖X‖ ^ 2) = -(29 / 20 : ℝ) * ‖X‖ ^ 2 := by ring
    simp only [decay, e, ← Real.exp_nat_mul, Nat.cast_ofNat, he]
  calc
    ‖f X‖ ^ 2 ≤ (C * radius X ^ d * decay X) ^ 2 := hsq
    _ = C ^ 2 * radius X ^ (2*d) * e X := by
      rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm d 2, hdec]
    _ ≤ C ^ 2 * ((2 : ℝ) ^ (2*d) * (1 + ‖X‖ ^ (2*d))) * e X :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (shifted_power_bound ‖X‖ (norm_nonneg X) (2*d)) (sq_nonneg C))
        (Real.exp_pos _).le
    _ = _ := by unfold K; ring

private theorem profile_value_bound (j : Fin 2) (X : Boson 2) :
    ‖gaussianProfile (widths j) X‖ ≤ decay X := by
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussianProfile_nonneg _ X)]
  have h := gaussianProfile_le j X
  rw [invariantS_norm] at h
  exact h

private theorem row_value_bound (M : AlgebraData 2) (v : Fermion 2) (r : Row)
    (hr : r ∈ rows) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ‖originalRow M v r X‖ ≤ C * radius X ^ r.polynomialDegree := by
  obtain ⟨C,hC,hb⟩ := originalRow_norm_le M v r
    ((rows_valid.2 r hr).2.1 ▸ (rows_valid.2 r hr).1)
  exact ⟨C,hC,fun X => (hb X).trans (mul_le_mul_of_nonneg_left
    (norm_pow_le_radius X _) hC)⟩

/-- Product rule bound stated independently of the concrete Fock carrier. -/
theorem product_fderiv_norm_le {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : E → ℝ) (P : E → V) (X : E)
    (hg : DifferentiableAt ℝ g X) (hP : DifferentiableAt ℝ P X) :
    ‖fderiv ℝ (fun Y => g Y • P Y) X‖ ≤
      ‖g X‖ * ‖fderiv ℝ P X‖ + ‖fderiv ℝ g X‖ * ‖P X‖ := by
  have he := fderiv_smul hg hP
  change fderiv ℝ (fun Y => g Y • P Y) X =
    g X • fderiv ℝ P X + (fderiv ℝ g X).smulRight (P X) at he
  rw [he]
  calc
    _ ≤ ‖g X • fderiv ℝ P X‖ + ‖(fderiv ℝ g X).smulRight (P X)‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]

theorem literalSection_fderiv_bound (M : AlgebraData 2) (v : Fermion 2) (r : Row)
    (hr : r ∈ rows) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X,
      ‖fderiv ℝ (literalSection M v r) X‖ ≤ C * radius X ^ (r.polynomialDegree + 1) * decay X := by
  obtain ⟨A,hA,hP⟩ := row_value_bound M v r hr
  obtain ⟨B,hB,hDP⟩ := originalRow_fderiv_bound M v r hr
  obtain ⟨D,hD,hDG⟩ := gaussianProfile_fderiv_bound r.width
  let c : ℝ := r.coefficient
  let G := gaussianProfile (widths r.width)
  let P := originalRow M v r
  let g : Boson 2 → ℝ := fun X => c * G X
  have hG : Differentiable ℝ G := (gaussianProfile_contDiff_one r.width).differentiable (by norm_num)
  have hPc : Differentiable ℝ P := (originalRow_contDiff M v r).differentiable (by norm_num)
  have hgc (X : Boson 2) : HasFDerivAt g (c • fderiv ℝ G X) X :=
    (hG X).hasFDerivAt.const_mul c
  refine ⟨|c| * (B + D*A), by positivity, fun X => ?_⟩
  have hg0 : ‖g X‖ ≤ |c| * decay X := by
    dsimp only [g]
    rw [norm_mul, Real.norm_eq_abs c]
    exact mul_le_mul_of_nonneg_left (profile_value_bound r.width X) (abs_nonneg c)
  have hgd : ‖fderiv ℝ g X‖ ≤ |c| * (D * radius X * decay X) := by
    rw [(hgc X).fderiv, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hDG X) (abs_nonneg c)
  have hp' : ‖fderiv ℝ P X‖ ≤ B * radius X ^ (r.polynomialDegree + 1) :=
    (hDP X).trans (mul_le_mul_of_nonneg_left
      (radius_pow_le X _ _ (by omega)) hB)
  change ‖fderiv ℝ (fun Y => g Y • P Y) X‖ ≤ _
  calc
    _ ≤ ‖g X‖ * ‖fderiv ℝ P X‖ + ‖fderiv ℝ g X‖ * ‖P X‖ :=
      product_fderiv_norm_le g P X (hgc X).differentiableAt (hPc X)
    _ ≤ (|c| * decay X) * (B * radius X ^ (r.polynomialDegree + 1)) +
        (|c| * (D * radius X * decay X)) * (A * radius X ^ r.polynomialDegree) :=
      add_le_add (mul_le_mul hg0 hp' (norm_nonneg _)
        (mul_nonneg (abs_nonneg c) (decay_nonneg X)))
        (mul_le_mul hgd (hP X) (norm_nonneg _)
          (mul_nonneg (abs_nonneg c)
            (mul_nonneg (mul_nonneg hD (radius_nonneg X)) (decay_nonneg X))))
    _ = _ := by rw [pow_succ]; ring

theorem literalSection_fderiv_memLp (M : AlgebraData 2) (v : Fermion 2) (r : Row)
    (hr : r ∈ rows) :
    MemLp (fderiv ℝ (literalSection M v r)) 2 (volume : Measure (Boson 2)) := by
  obtain ⟨C,hC,hb⟩ := literalSection_fderiv_bound M v r hr
  exact memLp_of_gaussian_envelope _ ((literalSection_contDiff M v r).continuous_fderiv
    (by norm_num)).aestronglyMeasurable C hC _ hb

theorem literalSection_quadratic_memLp (M : AlgebraData 2) (v : Fermion 2) (r : Row)
    (hr : r ∈ rows) :
    MemLp (fun X : Boson 2 => ‖X‖ ^ 2 • literalSection M v r X) 2 volume := by
  obtain ⟨A,hA,hP⟩ := row_value_bound M v r hr
  let c : ℝ := r.coefficient
  have hc : Continuous (fun X : Boson 2 => ‖X‖ ^ 2 • literalSection M v r X) :=
    (continuous_norm.pow 2).smul (literalSection_contDiff M v r).continuous
  refine memLp_of_gaussian_envelope _ hc.aestronglyMeasurable (|c| * A) (by positivity)
    (r.polynomialDegree + 2) (fun X => ?_)
  change ‖‖X‖ ^ 2 • ((c * gaussianProfile (widths r.width) X) • originalRow M v r X)‖ ≤ _
  rw [norm_smul_of_nonneg (sq_nonneg _), norm_smul, norm_mul, Real.norm_eq_abs c]
  calc
    _ ≤ radius X ^ 2 * ((|c| * decay X) * (A * radius X ^ r.polynomialDegree)) :=
      mul_le_mul (norm_pow_le_radius X 2)
        (mul_le_mul (mul_le_mul_of_nonneg_left (profile_value_bound r.width X) (abs_nonneg c))
          (hP X) (norm_nonneg _) (mul_nonneg (abs_nonneg c) (decay_nonneg X)))
        (mul_nonneg (mul_nonneg (abs_nonneg c)
          (norm_nonneg (gaussianProfile (widths r.width) X)))
          (norm_nonneg (originalRow M v r X)))
        (pow_nonneg (radius_nonneg X) _)
    _ = _ := by rw [pow_add]; ring

/-- Finite-list integration, with the output space abstract. -/
private theorem list_memLp {E W I : Type*} [MeasurableSpace E]
    [NormedAddCommGroup W] (μ : Measure E) (F : I → E → W) (rs : List I)
    (hm : ∀ r ∈ rs, MemLp (F r) 2 μ) :
    MemLp (fun X => (rs.map (fun r => F r X)).sum) 2 μ := by
  induction rs with
  | nil =>
    change MemLp (fun _ : E => (0 : W)) 2 μ
    exact MemLp.zero'
  | cons r rs ih =>
    change MemLp (F r + fun X => (rs.map (fun q => F q X)).sum) 2 μ
    exact (hm r List.mem_cons_self).add (ih fun q hq => hm q (List.mem_cons_of_mem _ hq))

/-- Differentiate the finite sum before invoking the independent L2 assembly. -/
private theorem list_hasFDerivAt {E V I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : I → E → V) (rs : List I) (X : E)
    (hd : ∀ r ∈ rs, DifferentiableAt ℝ (F r) X) :
    HasFDerivAt (fun Y => (rs.map (fun r => F r Y)).sum)
      (rs.map (fun r => fderiv ℝ (F r) X)).sum X := by
  induction rs with
  | nil => exact hasFDerivAt_const (0 : V) X
  | cons r rs ih =>
    change HasFDerivAt (F r + fun Y => (rs.map (fun q => F q Y)).sum)
      (fderiv ℝ (F r) X + (rs.map (fun q => fderiv ℝ (F q) X)).sum) X
    exact (hd r List.mem_cons_self).hasFDerivAt.add
      (ih fun q hq => hd q (List.mem_cons_of_mem _ hq))

private theorem list_derivative_memLp {E V I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure E)
    (F : I → E → V) (rs : List I)
    (hd : ∀ r ∈ rs, Differentiable ℝ (F r))
    (hm : ∀ r ∈ rs, MemLp (fderiv ℝ (F r)) 2 μ) :
    MemLp (fderiv ℝ (fun X => (rs.map (fun r => F r X)).sum)) 2 μ := by
  have he : fderiv ℝ (fun X => (rs.map (fun r => F r X)).sum) =
      (fun X => (rs.map (fun r => fderiv ℝ (F r) X)).sum) := by
    funext X
    exact (list_hasFDerivAt F rs X (fun r hr => hd r hr X)).fderiv
  rw [he]
  exact list_memLp (W := E →L[ℝ] V) μ (fun r => fderiv ℝ (F r)) rs hm

theorem originalGaussianTrial_fderiv_memLp (M : AlgebraData 2) (v : Fermion 2) :
    MemLp (fderiv ℝ (originalGaussianTrial M v)) 2 (volume : Measure (Boson 2)) := by
  change MemLp (fderiv ℝ (fun X : Boson 2 => (rows.map (fun r => literalSection M v r X)).sum)) 2 volume
  exact list_derivative_memLp volume (literalSection M v) rows
    (fun r _ => (literalSection_contDiff M v r).differentiable (by norm_num))
    (fun r hr => literalSection_fderiv_memLp M v r hr)

theorem originalGaussianTrial_quadratic_memLp (M : AlgebraData 2) (v : Fermion 2) :
    MemLp (fun X : Boson 2 => ‖X‖ ^ 2 • originalGaussianTrial M v X) 2 volume := by
  change MemLp (fun X : Boson 2 => ‖X‖ ^ 2 • (rows.map (fun r => literalSection M v r X)).sum) 2 volume
  have h (rs : List Row) (sub : ∀ r ∈ rs, r ∈ rows) :
      MemLp (fun X : Boson 2 => ‖X‖ ^ 2 • (rs.map (fun r => literalSection M v r X)).sum) 2 volume := by
    induction rs with
    | nil =>
      change MemLp (fun X : Boson 2 => ‖X‖ ^ 2 • (0 : Fermion 2)) 2 volume
      simp only [smul_zero]
      exact MemLp.zero'
    | cons r rs ih =>
      have he : (fun X : Boson 2 => ‖X‖ ^ 2 • ((r::rs).map (fun q => literalSection M v q X)).sum) =
          (fun X : Boson 2 => ‖X‖ ^ 2 • literalSection M v r X) +
          (fun X : Boson 2 => ‖X‖ ^ 2 • (rs.map (fun q => literalSection M v q X)).sum) := by
        funext X
        simp only [List.map_cons, List.sum_cons, smul_add, Pi.add_apply]
      rw [he]
      exact (literalSection_quadratic_memLp M v r (sub r List.mem_cons_self)).add
        (ih fun q hq => sub q (List.mem_cons_of_mem _ hq))
  exact h rows (fun _ hr => hr)

#print axioms shifted_power_bound
#print axioms memLp_of_gaussian_envelope
#print axioms product_fderiv_norm_le
#print axioms literalSection_fderiv_bound
#print axioms literalSection_fderiv_memLp
#print axioms literalSection_quadratic_memLp
#print axioms originalGaussianTrial_fderiv_memLp
#print axioms originalGaussianTrial_quadratic_memLp

end
end FCP.BFSSFixed52TrialIntegrability
