import BFSSFixed52WeightedMoments
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
namespace FCP.BFSSFixed52FirstGram
open MeasureTheory Real
open scoped Matrix
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments

theorem first_diagonal :
    (∫ y : Index → ℝ, (∏ i, y i ^ (if i = ((0 : Fin 9),(0 : Color)) then 2 else 0)) * exp (-(y ⬝ᵥ y))) =
       (1/2 : ℝ) * (√π)^27 := by
  rw [product_moment]
  congr 1
  rw [Finset.prod_eq_single ((0 : Fin 9),(0 : Color))]
  · norm_num [moment]
  · intro j _ hj
    simp [hj, moment]
  · simp

theorem first_off_diagonal :
    (∫ y : Index → ℝ, (∏ i, y i ^ (if i = ((0 : Fin 9),(0 : Color)) then 1 else if i = ((0 : Fin 9),(1 : Color)) then 1 else 0)) * exp (-(y ⬝ᵥ y))) = 0 := by
  rw [product_moment]
  have h : (∏ i : Index, moment (if i = ((0 : Fin 9),(0 : Color)) then 1 else if i = ((0 : Fin 9),(1 : Color)) then 1 else 0)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ ((0 : Fin 9),(0 : Color)))
    norm_num [moment]
  rw [h]
  norm_num
theorem diagonal (k : Index) :
    (∫ y : Index → ℝ, (y k)^2 * exp (-(y ⬝ᵥ y))) = (1/2 : ℝ) * (√π)^27 := by
  have H := product_moment (fun i => if i = k then 2 else 0)
  have h (y : Index → ℝ) : (∏ i, y i ^ (if i = k then 2 else 0)) = (y k)^2 := by
    classical
    rw [Finset.prod_eq_single k]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  simp_rw [h] at H
  have hprod : (∏ i : Index, moment (if i = k then 2 else 0)) = 1/2 := by
    classical
    rw [Finset.prod_eq_single k]
    · norm_num [moment]
    · intro i _ hi
      simp [hi, moment]
    · simp
  rw [hprod] at H
  norm_num at H
  exact H

theorem off_diagonal (k l : Index) (hkl : k ≠ l) :
    (∫ y : Index → ℝ, y k * y l * exp (-(y ⬝ᵥ y))) = 0 := by
  classical
  let d : Index → ℕ := fun i => (if i = k then 1 else 0) + (if i = l then 1 else 0)
  have H := product_moment d
  have hp (y : Index → ℝ) : (∏ i, y i ^ d i) = y k * y l := by
    simp only [d, pow_add, Finset.prod_mul_distrib]
    have hs (j : Index) : (∏ i : Index, y i ^ (if i = j then 1 else 0)) = y j := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [hs, hs]
  simp_rw [hp] at H
  have hz : (∏ i : Index, moment (d i)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [d, hkl, moment]
  rw [hz] at H
  simpa using H

private theorem coord_integrable (k l : Index) :
    Integrable (fun y : Index → ℝ => y k * y l * exp (-(y ⬝ᵥ y))) := by
  classical
  let d : Index → ℕ := fun i => (if i = k then 1 else 0) + (if i = l then 1 else 0)
  have hp (y : Index → ℝ) : (∏ i, y i ^ d i) = y k * y l := by
    simp only [d, pow_add, Finset.prod_mul_distrib]
    have hs (j : Index) : (∏ i : Index, y i ^ (if i = j then 1 else 0)) = y j := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [hs, hs]
  have he (y : Index → ℝ) : exp (-(y ⬝ᵥ y)) = ∏ i, exp (-(y i ^ 2)) := by
    rw [← Real.exp_sum]
    simp [dotProduct, sq]
  have hr (i : Index) : Integrable (fun x : ℝ => x ^ (d i) * exp (-(x^2))) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) (d i)] : (-1 : ℝ) < (d i : ℝ))
  have hi := Integrable.fintype_prod (μ := fun _ : Index => volume) hr
  simp_rw [Finset.prod_mul_distrib, hp, ← he] at hi
  exact hi

theorem linear_covariance (u v : Index → ℝ) :
    (∫ y : Index → ℝ, (∑ i, u i * y i) * (∑ j, v j * y j) * exp (-(y ⬝ᵥ y))) =
      ((∑ i, u i * v i) / 2) * (√π)^27 := by
  classical
  have hm (i j : Index) :
      (∫ y : Index → ℝ, (u i * v j) * (y i * y j * exp (-(y ⬝ᵥ y)))) =
        (if i = j then (u i * v j)/2 else 0) * (√π)^27 := by
    rw [integral_const_mul]
    by_cases h : i = j
    · subst j
      rw [show (fun y : Index → ℝ => y i * y i * exp (-(y ⬝ᵥ y))) =
        (fun y => (y i)^2 * exp (-(y ⬝ᵥ y))) by ext; ring, diagonal]
      simp
      ring
    · rw [off_diagonal i j h]
      simp [h]
  have he (y : Index → ℝ) : (∑ i, u i * y i) * (∑ j, v j * y j) * exp (-(y ⬝ᵥ y)) =
      ∑ i, ∑ j, (u i * v j) * (y i * y j * exp (-(y ⬝ᵥ y))) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum _ (fun j _ => (coord_integrable _ _).const_mul _), hm]
    simp [Finset.sum_div, Finset.sum_mul]
  · intro i _
    exact integrable_finsetSum _ (fun j _ => (coord_integrable i j).const_mul _)

theorem covariance (A : Mat) (ha : A.PosDef) (k l : Index) :
    (∫ x : Boson, x k * x l * exp (-quad A x.ofLp)) =
      ((block A)⁻¹ k l / 2) * ((√π)^27 / (√A.det)^9) := by
  classical
  obtain ⟨B, hB, hn, ht⟩ := insertion_transport ha
  have hm : Measurable (fun x : Index → ℝ => x k * x l) := by fun_prop
  rw [ht _ hm]
  have hc := linear_covariance (fun i => B⁻¹ k i) (fun i => B⁻¹ l i)
  have hi : (∑ i, B⁻¹ k i * B⁻¹ l i) = (block A)⁻¹ k l := by
    have he : B⁻¹ * (B⁻¹)ᵀ = (block A)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev, hB]
    have hh := congrFun (congrFun he k) l
    simpa [Matrix.mul_apply] using hh
  change (∫ y : Index → ℝ, ((∑ i, B⁻¹ k i * y i) * (∑ j, B⁻¹ l j * y j)) * exp (-(y ⬝ᵥ y))) / _ = _
  rw [hc, hi]
  ring

private theorem linear_integrable (u v : Index → ℝ) :
    Integrable (fun y : Index → ℝ => (∑ i, u i * y i) * (∑ j, v j * y j) * exp (-(y ⬝ᵥ y))) := by
  have he (y : Index → ℝ) : (∑ i, u i * y i) * (∑ j, v j * y j) * exp (-(y ⬝ᵥ y)) =
      ∑ i, ∑ j, (u i * v j) * (y i * y j * exp (-(y ⬝ᵥ y))) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (coord_integrable i j).const_mul _))

theorem gram (A : Mat) (ha : A.PosDef) (a b : Color) :
    (∫ x : Boson, (∑ i : Fin 9, x (i,a) * x (i,b)) * exp (-quad A x.ofLp)) =
      (9/2 * A⁻¹ a b) * ((√π)^27 / (√A.det)^9) := by
  classical
  obtain ⟨B, hB, hn, ht⟩ := insertion_transport ha
  have hm : Measurable (fun x : Index → ℝ => ∑ i : Fin 9, x (i,a) * x (i,b)) := by fun_prop
  rw [ht _ hm]
  have hi (i : Fin 9) : (∑ j, B⁻¹ (i,a) j * B⁻¹ (i,b) j) = A⁻¹ a b := by
    have he : B⁻¹ * (B⁻¹)ᵀ = (block A)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev, hB]
    have hh := congrFun (congrFun he (i,a)) (i,b)
    simpa [Matrix.mul_apply, block, Matrix.inv_kronecker, Matrix.kroneckerMap_apply] using hh
  change (∫ y : Index → ℝ, (∑ i : Fin 9, (∑ j, B⁻¹ (i,a) j * y j) * (∑ j, B⁻¹ (i,b) j * y j)) * exp (-(y ⬝ᵥ y))) / _ = _
  have he (y : Index → ℝ) : (∑ i : Fin 9, (∑ j, B⁻¹ (i,a) j * y j) * (∑ j, B⁻¹ (i,b) j * y j)) * exp (-(y ⬝ᵥ y)) = ∑ i : Fin 9, ((∑ j, B⁻¹ (i,a) j * y j) * (∑ j, B⁻¹ (i,b) j * y j)) * exp (-(y ⬝ᵥ y)) := by rw [Finset.sum_mul]
  simp_rw [he]
  rw [integral_finsetSum]
  · simp_rw [linear_covariance, hi]
    simp
    ring
  · intro i _
    exact linear_integrable _ _

#print axioms covariance
#print axioms gram
end FCP.BFSSFixed52FirstGram
