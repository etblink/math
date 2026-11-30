import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD9OrbitalSmoothCorePullback

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD9Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD9
open scoped BigOperators

theorem original_core_inverse_pullback (i : SpaceIndex) (t : ℝ)
    (f : SmoothCore 2) (X : Boson 2) :
    orbitalPlanePullback i t f X = f (orbitalPlaneIsometry i t X) ∧
      (orbitalPlanePullback i t).symm f X = f ((orbitalPlaneIsometry i t).symm X) :=
  ⟨orbitalPlanePullback_apply i t f X, orbitalPlanePullback_symm_apply i t f X⟩

theorem original_core_position_rotation (i : SpaceIndex) (t : ℝ) (k : SpaceIndex)
    (C : ColorIndex 2) (f : SmoothCore 2) :
    orbitalPlanePullback i t (AlgebraData.position (N := 2) k C f) =
      ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
        AlgebraData.position (N := 2) l C (orbitalPlanePullback i t f) :=
  orbitalPlanePullback_position i t k C f

#print axioms original_core_inverse_pullback
#print axioms original_core_position_rotation
end
end FCP.BFSSP3AuxHardyG18HBD9Independent
