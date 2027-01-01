import BMNMassKineticCore
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.CoreRotation FCP.BMNR1
open FCP.BFSSSU2PhysicalDomainL6G3 FCP.BMNMassAlgebra
variable {N : ℕ} (M : AlgebraData N)
def potentialCoeff (s : Fin 3) (r : FermionLabel N) : SourceEnd N :=
  ∑ α : SpinIndex, (unitV s α : ℂ) •
    RotationAlgebra.pot M.gamma M.structureConstant coord α r

def potentialOp (s : Fin 3) : SourceEnd N :=
  field (fun r => majorana M r.1 r.2) (potentialCoeff M s)

theorem charge_split (hG : ∀ i, M.gamma i = G i) (s : Fin 3) :
    sourceAllSpinorCharge M (unitV s) = kineticOp M s + potentialOp M s := by
  unfold sourceAllSpinorCharge kineticOp linearField potentialOp field
  simp only [charge_eq, RotationAlgebra.Q, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← kinetic_coefficient_eq M hG s r, ← mul_add]
  unfold potentialCoeff
  simp only [← Finset.sum_add_distrib, ← smul_add, Finset.mul_sum, mul_smul_comm]

#print axioms charge_split
