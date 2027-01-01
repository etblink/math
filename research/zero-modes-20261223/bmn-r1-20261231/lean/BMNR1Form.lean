import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The scalar and summation part of R1. These results are conditional on
the three form identities, and on actual Fourier norm decompositions.
No BFSS domain or torus representation is presumed. -/
set_option autoImplicit false
namespace FCP.BMNR1Form
open Filter Topology

theorem signed_comparison (q j m : ℝ)
    (ha : 0 ≤ q - 5*m*j) (hb : 0 ≤ q + 3*m*j) :
    4*m*|j| ≤ q-m*j := by
  by_cases hj : 0 ≤ j
  · rw [abs_of_nonneg hj]
    linarith only [ha]
  · rw [abs_of_neg (lt_of_not_ge hj)]
    linarith only [hb]

theorem coercivity (q j m : ℝ) (ha : 0 ≤ q-5*m*j) :
    (4/5 : ℝ)*q ≤ q-m*j := by
  linarith only [ha]

theorem half_integer_abs (n : ℤ) : (1/2 : ℝ) ≤ |(n : ℝ) + 1/2| := by
  by_cases h : 0 ≤ n
  · have h' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h' : n ≤ -1 := by omega
    have h'' : (n : ℝ) ≤ -1 := by exact_mod_cast h'
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- A single half-integer weight supports the sharp gap. s is the norm square. -/
theorem component_gap (q m s : ℝ) (n : ℤ) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (ha : 0 ≤ q-5*m*((n:ℝ)+1/2)*s)
    (hb : 0 ≤ q+3*m*((n:ℝ)+1/2)*s) :
    2*m*s ≤ q-m*((n:ℝ)+1/2)*s := by
  have h := signed_comparison q (((n:ℝ)+1/2)*s) m (by simpa [mul_assoc] using ha)
    (by simpa [mul_assoc] using hb)
  rw [abs_mul, abs_of_nonneg hs] at h
  have h2 := mul_le_mul_of_nonneg_left (half_integer_abs n) (show 0 ≤ 4*m*s by positivity)
  nlinarith only [h,h2]

/-- Sum component bounds, assuming the two norm-square Parseval identities.
Neither commutation of the charge with the circle nor an unbounded generator
domain condition on the original vector is needed in this consumer. -/
theorem parseval_gap {ι : Type*} (s e : ι → ℝ) (S E m : ℝ)
    (hs : HasSum s S) (he : HasSum e E)
    (h : ∀ k, 2*m*s k ≤ e k) : 2*m*S ≤ E := by
  exact hasSum_le h (hs.mul_left (2*m)) he

/-- Core-to-graph transfer: the final bound uses only the two norm limits. -/
theorem limit_gap (m : ℝ) (s e : ℕ → ℝ) (S E : ℝ)
    (hs : Filter.Tendsto s Filter.atTop (nhds S))
    (he : Filter.Tendsto e Filter.atTop (nhds E))
    (h : ∀ n, 2*m*s n ≤ e n) : 2*m*S ≤ E := by
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hs) he h

end FCP.BMNR1Form

#print axioms FCP.BMNR1Form.signed_comparison
#print axioms FCP.BMNR1Form.coercivity
#print axioms FCP.BMNR1Form.half_integer_abs
#print axioms FCP.BMNR1Form.component_gap
#print axioms FCP.BMNR1Form.parseval_gap
#print axioms FCP.BMNR1Form.limit_gap
