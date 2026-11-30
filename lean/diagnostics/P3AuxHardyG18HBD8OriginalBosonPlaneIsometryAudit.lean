import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD8OrbitalPlaneIsometry

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD8Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open scoped BigOperators

theorem original_boson_plane_coordinates (i : SpaceIndex) (t : ℝ) (X : Boson 2)
    (k : SpaceIndex) (C : ColorIndex 2) :
    orbitalPlaneIsometry i t X (k, C) =
        (∑ l : SpaceIndex, realSpatialPlaneRotation i t l k * X (l, C)) ∧
      (orbitalPlaneIsometry i t).symm X (k, C) =
        ∑ l : SpaceIndex, realSpatialPlaneRotation i t k l * X (l, C) :=
  ⟨orbitalPlaneIsometry_apply i t X k C, orbitalPlaneIsometry_symm_apply i t X k C⟩

#print axioms original_boson_plane_coordinates
end
end FCP.BFSSP3AuxHardyG18HBD8Independent
