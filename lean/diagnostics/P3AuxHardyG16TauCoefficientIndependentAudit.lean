import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG16TauCoefficientJoin
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQF1OriginalNativeChargeForm

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG16TauCoefficientIndependent
noncomputable section
open OAI OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyG16TauCoefficientJoin
open scoped BigOperators

theorem pairedHardyTauFourPlaneWeightedNormAudit (X : Boson 2) (v : Fermion 2) :
    (∑ α : SpinIndex,
      ‖(∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) α X) v‖ ^ 2) =
    (∑ A : ColorIndex 2, ∑ k : SpaceIndex,
      (if k = (8 : SpaceIndex) then (16 : ℝ) / 1568 else 61 / 1568) *
        (X (k, A)) ^ 2) * ‖v‖ ^ 2 :=
  originalHardyTau_fourPlane_weighted_norm_sq pairedAlgebraData X v

#print axioms pairedHardyTauFourPlaneWeightedNormAudit
end
end FCP.BFSSP3AuxHardyG16TauCoefficientIndependent
