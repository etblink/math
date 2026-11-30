import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD10OrbitalCoordinateDerivative

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD10Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD9 FCP.BFSSP3AuxHardyG18HBD10
open scoped BigOperators

theorem original_core_coordinate_derivative_rotation (i : SpaceIndex) (t : ℝ)
    (k : SpaceIndex) (C : ColorIndex 2) (f : SmoothCore 2) :
    orbitalPlanePullback i t (AlgebraData.coordinateDerivative (N := 2) k C f) =
      ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
        AlgebraData.coordinateDerivative (N := 2) l C (orbitalPlanePullback i t f) :=
  orbitalPlanePullback_coordinateDerivative i t k C f

#print axioms original_core_coordinate_derivative_rotation
end
end FCP.BFSSP3AuxHardyG18HBD10Independent
