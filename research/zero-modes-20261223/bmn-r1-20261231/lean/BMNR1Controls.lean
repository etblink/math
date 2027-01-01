import BMNR1Spin
import BMNR1Form

/-! False alternatives, with exact counterexamples. -/
namespace FCP.BMNR1
theorem wrong_rotation_sign : r (v 0) 0 1 ≠ -8 := by decide

theorem wrong_cubic_sign : cyclic (v 0) 0 1 2 ≠ 24 := by decide

/-- The stronger scalar gap 3 is false even at unit mass and unit norm:
q=5/2, j=1/2 saturates the original comparison with energy 2. -/
theorem scalar_gap_sharp :
    0 ≤ (5/2 : ℝ) - 5*(1/2) ∧
    0 ≤ (5/2 : ℝ) + 3*(1/2) ∧
    (5/2 : ℝ) - 1/2 < 3 := by norm_num
end FCP.BMNR1

#print axioms FCP.BMNR1.wrong_rotation_sign
#print axioms FCP.BMNR1.wrong_cubic_sign
#print axioms FCP.BMNR1.scalar_gap_sharp
