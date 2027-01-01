import BMNCubic
namespace FCP.BMNR1
theorem reorder {D C I E : Type*} [Fintype D] [Fintype C] [Fintype I] [AddCommMonoid E]
    (f : D → C → I → C → C → I → I → E) :
    (∑ d, ∑ a, ∑ k, ∑ b, ∑ c, ∑ i, ∑ j, f d a k b c i j) =
    ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, ∑ d, f d a k b c i j := by
  conv_lhs => enter [2, d, 2, a, 2, k, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, d, 2, a, 2, k]; rw [Finset.sum_comm]
  conv_lhs => enter [2, d, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, d]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, d, 2, a, 2, k, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, d, 2, a, 2, k]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, d, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, d]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, j, 2, d]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, j, 2, k]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, j, 2, k, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, j, 2, k, 2, a, 2, b]; rw [Finset.sum_comm]

