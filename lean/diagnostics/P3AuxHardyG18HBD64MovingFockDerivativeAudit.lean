import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD64MovingFockDerivative

/-! Independent actual paired color-quadratic generator consumer. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD64Independent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD24
open FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant
open FCP.BFSSP3AuxHardyG18HBD63 FCP.BFSSP3AuxHardyG18HBD64

theorem original_fock_plane_zero_identity (v : Fermion 2) :
    planeFiber pairedAlgebraData 0 0 v = v :=
  planeFiber_zero_apply pairedAlgebraData 0 v

#print axioms original_fock_plane_zero_identity

theorem original_moving_fock_zero_derivative (η : SpinIndex → SmoothCore 2)
    (a : SpinIndex) (X : Boson 2) :
    HasDerivAt (fun t : ℝ => planeFiber pairedAlgebraData 0 t
      (η a (orbitalPlaneIsometry 0 t X)))
      (originalColorQuadratic
        (Matrix.of fun b d => pairedAlgebraData.sourceSpinPlaneGenerator 0 8 b d / 2)
        (η a X) +
        fderiv ℝ (η a : Boson 2 → Fermion 2) X (orbitalVelocity 0 X)) 0 := by
  rw [← pairedPlaneK_eq_colorQuadratic]
  exact movingPlaneFiber_hasDerivAt_zero pairedAlgebraData 0 (η a) X

#print axioms original_moving_fock_zero_derivative
end
end FCP.BFSSP3AuxHardyG18HBD64Independent
