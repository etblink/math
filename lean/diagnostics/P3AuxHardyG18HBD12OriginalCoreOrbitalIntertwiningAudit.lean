import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD12PairedCoreOrbitalIntertwining

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD12Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD12
open scoped BigOperators

theorem original_paired_core_orbital_columns (i : SpaceIndex) (t : ℝ)
    (k : SpaceIndex) (C : ColorIndex 2) (f : SmoothCore 2) :
    (pairedPlaneCoreAction i t (AlgebraData.position (N := 2) k C f) =
      ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
        AlgebraData.position (N := 2) l C (pairedPlaneCoreAction i t f)) ∧
    (pairedPlaneCoreAction i t (AlgebraData.coordinateDerivative (N := 2) k C f) =
      ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
        AlgebraData.coordinateDerivative (N := 2) l C (pairedPlaneCoreAction i t f)) :=
  ⟨pairedPlaneCoreAction_position i t k C f, pairedPlaneCoreAction_coordinateDerivative i t k C f⟩

#print axioms original_paired_core_orbital_columns
end
end FCP.BFSSP3AuxHardyG18HBD12Independent
