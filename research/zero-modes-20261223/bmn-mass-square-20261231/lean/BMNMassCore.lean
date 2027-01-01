import BMNMassAlgebra
import BMNMassSpinBase
import CoreRotation

/-! Literal smooth-core binding of the quadratic mass contribution and
uncontracted CAR cross term. The h-dependent deformation, common massless
square, closed forms and Fourier lower bound are not asserted here. -/
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open scoped BigOperators
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData OAI.BFSSGamma
open FCP.BMNMassAlgebra FCP.CoreRotation FCP.BFSSSU2PhysicalDomainL6G3 FCP.BMNR1

variable {N : ℕ}

def massCoefficient (k : Fin 3) (s : FermionLabel N) : SourceEnd N :=
  coefficient coord (fun i => realMass i (unitV k)) s

def massOp (M : AlgebraData N) (k : Fin 3) : SourceEnd N :=
  linearField coord (fun i => realMass i (unitV k)) (fun s => majorana M s.1 s.2)

def massiveCharge (M : AlgebraData N) (k : Fin 3) (m : ℝ) : SourceEnd N :=
  sourceAllSpinorCharge M (unitV k) + (m : ℂ) • massOp M k

def massRadius (N : ℕ) : SourceEnd N :=
  ∑ c : ColorIndex N, ∑ i : Axis,
    (((weight i : ℝ)^2 : ℝ) : ℂ) • (coord i c * coord i c)

theorem mass_square_core (M : AlgebraData N) (k : Fin 3) :
    massOp M k * massOp M k = (1/2 : ℂ) • massRadius N := by
  unfold massOp massRadius
  apply mass_square
  · intro r s
    exact sourceFermionAction_CAR M r s
  · intro i c s
    exact (core_relations M).xt i c s.1 s.2
  · intro i c j d
    exact (core_relations M).xx i c j d
  · intro i j
    change realDot (realMass j (unitV k)) (realMass i (unitV k)) = _
    rw [unit_mass_gram]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]

def crossTerm (M : AlgebraData N) (k : Fin 3) : SourceEnd N :=
  (∑ s : FermionLabel N, massCoefficient k s * sourceAllSpinorCoefficient M (unitV k) s) +
    ∑ r : FermionLabel N, ∑ s : FermionLabel N,
      majorana M r.1 r.2 * majorana M s.1 s.2 *
        (sourceAllSpinorCoefficient M (unitV k) r * massCoefficient k s -
          massCoefficient k s * sourceAllSpinorCoefficient M (unitV k) r)

/-- The original all-spinor charge is used, rather than an abstract proxy. -/
theorem mass_cross_core (M : AlgebraData N) (k : Fin 3) :
    sourceAllSpinorCharge M (unitV k) * massOp M k +
      massOp M k * sourceAllSpinorCharge M (unitV k) = crossTerm M k := by
  rw [sourceAllSpinorCharge_factorization]
  unfold massOp linearField field crossTerm massCoefficient
  apply FCP.RotationAlgebra.linear_anti
  · intro r s
    exact sourceFermionAction_CAR M r s
  · intro r s
    exact sourceAllSpinorCoefficient_comm_fermion M (unitV k) r s
  · intro r s
    apply coefficient_comm
    intro i c
    exact (core_relations M).xt i c s.1 s.2

private theorem expand_square {R : Type*} [Ring R] [Algebra ℂ R]
    (Q L C V : R) (m : ℂ) (hc : Q * L + L * Q = C)
    (hv : L * L = (1/2 : ℂ) • V) :
    (Q + m • L) * (Q + m • L) = Q * Q + m • C + (m^2/2) • V := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hv, smul_add, smul_smul]
  rw [show m * (m * (1/2 : ℂ)) = m^2/2 by ring, ← hc, smul_add]
  abel

theorem massive_square_core (M : AlgebraData N) (k : Fin 3) (m : ℝ) :
    massiveCharge M k m * massiveCharge M k m =
      sourceAllSpinorCharge M (unitV k) * sourceAllSpinorCharge M (unitV k) +
        (m : ℂ) • crossTerm M k + ((m : ℂ)^2/2) • massRadius N := by
  exact expand_square _ _ _ _ _ (mass_cross_core M k) (mass_square_core M k)

end
end FCP.BMNMassCore

#print axioms FCP.BMNMassCore.mass_square_core
#print axioms FCP.BMNMassCore.mass_cross_core
#print axioms FCP.BMNMassCore.massive_square_core
