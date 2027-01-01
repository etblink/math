import BMNEvaluated
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.CoreRotation FCP.BMNR1
open FCP.BFSSSU2PhysicalDomainL6G3 FCP.BMNMassAlgebra
variable {N : ℕ} (M : AlgebraData N)

theorem square_evaluated (hG : ∀ i, M.gamma i = G i) (k : Fin 3) (m : ℝ) :
    massiveCharge M k m * massiveCharge M k m =
      sourceAllSpinorCharge M (unitV k) * sourceAllSpinorCharge M (unitV k) +
        (m : ℂ) • ((∑ c : ColorIndex N, ∑ j : Axis, ∑ i : Axis,
          (((rExpected k i j : ℝ) / 4 : ℝ) : ℂ) • (coord j c * momentum i c)) +
          (-Complex.I / 4) • spinBilinear (fun s => majorana M s.1 s.2) (kineticSpinTable k) +
          (-6 : ℂ) • volume M 0 1 2) + ((m : ℂ)^2/2) • massRadius N := by
  have h := mass_cross_core M k
  rw [charge_split M hG, add_mul, mul_add] at h
  rw [massive_square_core, ← h, ← kinetic_mass_core, ← potential_evaluated M hG k]
  rw [add_add_add_comm (kineticOp M k * massOp M k) (potentialOp M k * massOp M k)]

#print axioms square_evaluated
