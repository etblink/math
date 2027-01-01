import BMNMassKinetic
import BMNMassCore
import BMNMassRows

/-! Bind the normalized kinetic-mass cross term to the actual core Weyl-CAR
representation. The source spinor contraction uses the gamma identification. -/
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open scoped BigOperators Matrix
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData OAI.BFSSGamma
open FCP.BMNMassAlgebra FCP.CoreRotation FCP.BFSSSU2PhysicalDomainL6G3 FCP.BMNR1

variable {N : ℕ}

def kineticOp (M : AlgebraData N) (k : Fin 3) : SourceEnd N :=
  linearField momentum (fun i => realA i (unitV k)) (fun s => majorana M s.1 s.2)

/-- Contract the literal abstract kinetic coefficient in the upstream
CoreRotation.charge_eq theorem against the normalized spinor. -/
theorem kinetic_coefficient_eq (M : AlgebraData N)
    (hG : ∀ i, M.gamma i = G i) (k : Fin 3) (s : FermionLabel N) :
    (∑ α : BMNR1.Spin, (unitV k α : ℂ) •
      FCP.RotationAlgebra.kin M.gamma momentum α s) =
      coefficient momentum (fun i => realA i (unitV k)) s := by
  unfold FCP.RotationAlgebra.kin coefficient
  simp only [Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, ← Complex.ofReal_sum]
  have h := congrFun (unit_gamma_row M hG i k) s.1
  exact congrArg (fun a : ℝ => (a : ℂ) • momentum i s.2) h

theorem kinetic_mass_core (M : AlgebraData N) (k : Fin 3) :
    kineticOp M k * massOp M k + massOp M k * kineticOp M k =
      (∑ c : ColorIndex N, ∑ j : Axis, ∑ i : Axis,
        (((rExpected k i j : ℝ) / 4 : ℝ) : ℂ) • (coord j c * momentum i c)) +
        (-Complex.I / 4) • spinBilinear (fun s => majorana M s.1 s.2) (kineticSpinTable k) := by
  unfold kineticOp massOp
  apply kinetic_mass_normalized
  · intro r s
    exact sourceFermionAction_CAR M r s
  · intro i c s
    exact (core_relations M).pt i c s.1 s.2
  · intro i c s
    exact (core_relations M).xt i c s.1 s.2
  · intro i c j d
    exact (core_relations M).px i c j d

end
end FCP.BMNMassCore
#print axioms FCP.BMNMassCore.kinetic_coefficient_eq
#print axioms FCP.BMNMassCore.kinetic_mass_core
