import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD14KineticEntriesAndOperator

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD14Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD14
open scoped BigOperators Matrix.Norms.Operator

theorem original_paired_kinetic_entry (i : SpaceIndex) (hi : i ≠ 8)
    (t : ℝ) (j : SpaceIndex) (α β : SpinIndex) :
    (∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) * (↑(pairedAlgebraData.gamma j ν β) : ℂ)) =
      ∑ k : SpaceIndex, ∑ b : SpinIndex, (↑(realSpatialPlaneRotation i t j k) : ℂ) *
        ((↑(pairedAlgebraData.gamma k α b) : ℂ) * (↑(realSpinPlaneRotation pairedAlgebraData i t β b) : ℂ)) :=
  kinetic_gamma_entry pairedAlgebraData i hi t j α β

theorem original_paired_kinetic_operator (i : SpaceIndex) (t : ℝ)
    (b : SpinIndex) (k : SpaceIndex) (C : ColorIndex 2) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t
        (pairedAlgebraData.fermionAction b C (AlgebraData.coordinateDerivative (N := 2) k C f)) =
      ∑ a : SpinIndex, ∑ l : SpaceIndex,
        ((↑(realSpinPlaneRotation pairedAlgebraData i t a b) : ℂ) *
          (↑(realSpatialPlaneRotation i t l k) : ℂ)) •
        pairedAlgebraData.fermionAction a C
          (AlgebraData.coordinateDerivative (N := 2) l C (pairedPlaneCoreAction i t f)) :=
  paired_kinetic_operator_intertwining i t b k C f

#print axioms original_paired_kinetic_entry
#print axioms original_paired_kinetic_operator
end
end FCP.BFSSP3AuxHardyG18HBD14Independent
