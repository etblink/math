import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD45OrbitalFiniteTurns
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD9OrbitalSmoothCorePullback

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD45Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18E FCP.BFSSP3AuxHardyG18HBD9 FCP.BFSSP3AuxHardyG18HBD45

theorem original_smooth_orbital_half_turn (i : SpaceIndex) (f : SmoothCore 2) (X : Boson 2) :
    orbitalPlanePullback i Real.pi f X = f (halfSpatial i X) := by
  rw [orbitalPlanePullback_apply, orbitalPlaneIsometry_pi]

#print axioms original_smooth_orbital_half_turn

theorem original_smooth_orbital_quarter_turn (i : SpaceIndex) (f : SmoothCore 2) (X : Boson 2) :
    orbitalPlanePullback i (Real.pi / 2) f X = f (quarterSpatial i X) := by
  rw [orbitalPlanePullback_apply, orbitalPlaneIsometry_pi_div_two]

#print axioms original_smooth_orbital_quarter_turn
end
end FCP.BFSSP3AuxHardyG18HBD45Independent
