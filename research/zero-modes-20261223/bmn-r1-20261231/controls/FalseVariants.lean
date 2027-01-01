import BMNR1Spin
import BMNR1Form
namespace FCP.BMNR1

example : r (v 0) 0 1 = -8 := by decide
example : cyclic (v 0) 0 1 2 = 24 := by decide
example : (3 : ℝ) ≤ (5/2 : ℝ) - 1/2 := by norm_num

end FCP.BMNR1
