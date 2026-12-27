import HalfTurnPhase
import Transport
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OP2cNonzeroOriginalGaugeVacuum
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6G6SOriginalGaugeVacuumIdentificationProbe

/-! LOCAL CANDIDATE, not qualified. `HalfTurnPhase.phase` for the original paired SU(2) gauge action. -/
set_option autoImplicit false
set_option maxRecDepth 8192

namespace FCP.GaugeHalfTurn
noncomputable section
open OAI.BFSSQuantum FCP.HalfTurnPhase FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4B
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

/-- The element `i m·σ` of SU(2) for `m = axis c u v`. -/
def element (c : Fin 3) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) : GaugeGroup 2 := ⟨FCP.Transport.half (axis c u v), FCP.Transport.half_mem ((axis_unit c).trans huv)⟩

theorem element_adjoint (c : Fin 3) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (A B : Fin 3) : pairedAlgebraData.adjointCoefficient (element c huv) A B = turnMatrix (axis c u v) A B := by
  have h := FCP.Transport.half_adjoint ((axis_unit c).trans huv) B A
  refine Eq.trans h ?_
  unfold turnMatrix
  rw [mul_right_comm]
  simp only [eq_comm]

/-- The vacuum cancels in neighbouring pairs, for every two colours. -/
theorem vacuum_pair (j : Fin 8) (A B : Fin 3) (h : A ≠ B) :
    pairedAlgebraData.theta ⟨2 * j.1, by omega⟩ A (pairedAlgebraData.theta ⟨2 * j.1, by omega⟩ B fermionVacuum) + pairedAlgebraData.theta ⟨2 * j.1 + 1, by omega⟩ A (pairedAlgebraData.theta ⟨2 * j.1 + 1, by omega⟩ B fermionVacuum) = 0 := by
  have h1 := FCP.BFSSSU2PhysicalDomainL6G6Q.sourcePairedTheta_twoSpin_vacuumCancellation j A B h
  rw [FCP.BFSSSU2PhysicalDomainL6G6S.source24ModeVacuum_eq_actualGaugeVacuum] at h1
  have e0 : spinPairEquiv.symm (j, (0 : Fin 2)) = (⟨2 * j.1, by omega⟩ : Fin 16) := Fin.ext (by change 0 + 2 * j.1 = 2 * j.1; omega)
  have e1 : spinPairEquiv.symm (j, (1 : Fin 2)) = (⟨2 * j.1 + 1, by omega⟩ : Fin 16) := Fin.ext (by change 1 + 2 * j.1 = 2 * j.1 + 1; omega)
  rw [e0, e1] at h1
  exact h1

theorem theta_car (A : AlgebraData 2) (α β : Fin 16) (a b : Fin 3) (y : Fermion 2) : A.theta α a (A.theta β b y) + A.theta β b (A.theta α a y) = if α = β ∧ a = b then y else 0 := FCP.SliceGap.theta_car A α β a b y

/-- The gauge action as a linear map. -/
def act (g : GaugeGroup 2) : Module.End ℂ (Fermion 2) := ((G).fermion g).toLinearEquiv.toLinearMap

theorem act_vacuum (g : GaugeGroup 2) : act g fermionVacuum = fermionVacuum := FCP.BFSSOriginalGaugeVacuumOP2C.originalFermionVacuum_fixed g

theorem act_theta (g : GaugeGroup 2) (α : Fin 16) (A : Fin 3) (y : Fermion 2) : act g (pairedAlgebraData.theta α A y) = ∑ B : Fin 3, (pairedAlgebraData.adjointCoefficient g A B : ℂ) • pairedAlgebraData.theta α B (act g y) := (G).fermion_adjoint g α A y

/-- **The original gauge half-turn is the product of 32 Majoranas**, about every axis in the plane of the heavy colours. -/
theorem gauge_half (c : Fin 3) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) : act (element c huv) = halfAbout pairedAlgebraData.theta c u v :=
  phase (theta_car pairedAlgebraData) c huv pairedAlgebraData.theta_irreducible
    (fun α A y => (act_theta (element c huv) α A y).trans (Finset.sum_congr rfl fun B _ => by rw [element_adjoint c huv A B]))
    FCP.BFSSOriginalGaugeVacuumOP2C.originalFermionVacuum_ne_zero (act_vacuum _) vacuum_pair

#print axioms element_adjoint
#print axioms vacuum_pair
#print axioms gauge_half
end
end FCP.GaugeHalfTurn
