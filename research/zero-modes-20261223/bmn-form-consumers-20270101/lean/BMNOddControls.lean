import BMNModeAverages
import BMNEquality

/-! Concrete controls on the logical scope of the comparison. -/
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNOdd.Controls
open scoped BigOperators

/-- The angular mean can vanish even with two nonzero odd weights. -/
theorem opposite_weights :
    weight 0 + weight (-1) = 0 ∧ |weight 0| + |weight (-1)| = 1 := by
  norm_num [weight]

/-- The first high mode saturates the strengthened estimate in the scalar
comparison. Raising its high-mode coefficient to 5 is invalid. -/
theorem high_constant_sharp :
    (0 : ℝ) ≤ 15/2 - 5*weight 1 ∧
    (0 : ℝ) ≤ 15/2 + 3*weight 1 ∧
    (15/2 : ℝ) - weight 1 = 2 + 4*highPart 1 1 ∧
    (15/2 : ℝ) - weight 1 < 2 + 5*highPart 1 1 := by
  norm_num [weight, highPart]

/-- Input orthogonality alone cannot give output Bessel without form
symmetry. D(x,y)=x+y cancels the two components on f=(1,-1).
A concrete counterexample to the resulting false scalar inequality. -/
theorem missing_form_symmetry_control :
    ¬ (‖(1 : ℂ)‖ ^ 2 + ‖(-1 : ℂ)‖ ^ 2 ≤ ‖(1 : ℂ) + (-1 : ℂ)‖ ^ 2) := by
  simp

/-- The off-diagonal pairings can be purely imaginary. Real coefficients
are necessary. Complex coefficients (1,i) make the sum vanish. -/
theorem complex_coefficient_control :
    inner ℂ (1 : ℂ) Complex.I + inner ℂ Complex.I (1 : ℂ) = 0 ∧
    ‖(1 : ℂ) + Complex.I * Complex.I‖ ^ 2 = 0 := by
  simp [RCLike.inner_apply, Complex.I_mul_I]

end FCP.BMNOdd.Controls
#print axioms FCP.BMNOdd.Controls.opposite_weights
#print axioms FCP.BMNOdd.Controls.high_constant_sharp
#print axioms FCP.BMNOdd.Controls.missing_form_symmetry_control
#print axioms FCP.BMNOdd.Controls.complex_coefficient_control
