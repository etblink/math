import BFSSFixed52WeightedMoments
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
namespace FCP.BFSSFixed52FirstGram
open MeasureTheory Real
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
#print axioms first_diagonal
#print axioms first_off_diagonal
end FCP.BFSSFixed52FirstGram
