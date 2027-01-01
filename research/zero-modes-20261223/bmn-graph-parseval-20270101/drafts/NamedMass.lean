import MassColumn
import BMNMassCore
/-! Pending compilation against the earlier angular development. -/
set_option autoImplicit false
namespace FCP.BMNDilation
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BMNR1
variable {N : ℕ}
theorem named_mass (M : AlgebraData N) (hg : ∀ i, M.gamma i = G i) (k : Fin 3) :
    BMNMassCore.massOp M k = linearField M
      (fun i b => (bmnRow M.gamma (unitV k) i b : ℂ)) := by
  rw [← ordered_eq]
  have hh : bmnRow M.gamma (unitV k) = fun i => realMass i (unitV k) := by
    funext i b
    simp only [bmnRow, realMass, realT, hg, mu, weight]
    split <;> norm_num
  rw [hh]
  rfl
#print axioms named_mass
end FCP.BMNDilation
