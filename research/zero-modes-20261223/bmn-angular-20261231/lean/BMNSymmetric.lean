import BMNChargeSplit
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.CoreRotation FCP.BMNR1
open FCP.BFSSSU2PhysicalDomainL6G3 FCP.BMNMassAlgebra
variable {N : ℕ} (M : AlgebraData N)

theorem linear_field_symm (x : Axis → ColorIndex N → SourceEnd N)
    (a : Axis → Spin → ℝ) (hx : ∀ i c, CoreSymmetric (x i c))
    (hxt : ∀ i c (r : FermionLabel N), Commute (x i c) (majorana M r.1 r.2)) :
    CoreSymmetric (linearField x a (fun r => majorana M r.1 r.2)) := by
  unfold linearField field coefficient
  apply coreSymmetric_sum
  intro r _
  rw [Finset.mul_sum]
  apply coreSymmetric_sum
  intro i _
  rw [mul_smul_comm]
  apply coreSymmetric_real_smul
  exact coreSymmetric_comp (M.fermionAction_symmetric r.1 r.2) (hx i r.2) (hxt i r.2 r).eq.symm

theorem mass_symmetric (k : Fin 3) : CoreSymmetric (massOp M k) := by
  unfold massOp
  exact linear_field_symm M coord _ (fun i c => position_symmetric i c)
    (fun i c r => (core_relations M).xt i c r.1 r.2)

theorem kinetic_symmetric (k : Fin 3) : CoreSymmetric (kineticOp M k) := by
  unfold kineticOp
  exact linear_field_symm M momentum _ (fun i c => momentum_symmetric i c)
    (fun i c r => (core_relations M).pt i c r.1 r.2)

theorem potential_symmetric (hG : ∀ i, M.gamma i = G i) (k : Fin 3) :
    CoreSymmetric (potentialOp M k) := by
  have h : potentialOp M k = sourceAllSpinorCharge M (unitV k) - kineticOp M k := by
    rw [charge_split M hG]
    abel
  rw [h, sub_eq_add_neg]
  apply coreSymmetric_add
  · unfold sourceAllSpinorCharge
    apply coreSymmetric_sum
    intro a _
    exact coreSymmetric_real_smul (M.charge_symmetric a) _
  · simpa using coreSymmetric_real_smul (kinetic_symmetric M k) (-1)

#print axioms linear_field_symm
#print axioms mass_symmetric
#print axioms kinetic_symmetric
#print axioms potential_symmetric
