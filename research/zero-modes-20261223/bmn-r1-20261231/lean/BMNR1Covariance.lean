import BMNR1Spin

/-! Infinitesimal mass covariance under the four selected torus planes,
checked on every integer coordinate spinor. This is a matrix coefficient
certificate, not exponentiation of the physical rotation action. -/
set_option autoImplicit false
namespace FCP.BMNR1

def leftAxis : Fin 4 → Axis := ![0,3,5,7]
def rightAxis : Fin 4 → Axis := ![1,4,6,8]

def planeAct (k : Fin 4) (z : Vec) : Vec :=
  act (leftAxis k) (act (rightAxis k) z)

def covLhs (k : Fin 4) (i : Axis) (z : Vec) (a : Spin) : ℤ :=
  planeAct k (mass i z) a - mass i (planeAct k z) a

def covRhs (k : Fin 4) (i : Axis) (z : Vec) (a : Spin) : ℤ :=
  if i = rightAxis k then 2 * mass (leftAxis k) z a
  else if i = leftAxis k then -2 * mass (rightAxis k) z a
  else 0

/-- All matrix entries of [gamma_p gamma_q, L_i] in the four planes.
The spin generator is half of gamma_p gamma_q. -/
theorem mass_covariance_entries (k : Fin 4) (i : Axis) (a b : Spin) :
    covLhs k i (basis b) a = covRhs k i (basis b) a := by
  revert b
  fin_cases k <;> fin_cases i <;> fin_cases a <;> decide

end FCP.BMNR1

#print axioms FCP.BMNR1.mass_covariance_entries
