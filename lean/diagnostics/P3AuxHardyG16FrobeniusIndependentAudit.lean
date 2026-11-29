import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG16FrobeniusRefolding
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQF1OriginalNativeChargeForm

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG16FrobeniusIndependent
noncomputable section
open OAI OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyG2OriginalPlaneCoefficientTrace
open FCP.BFSSP3AuxHardyG16FrobeniusRefolding
open scoped BigOperators

theorem pairedHardyYFourPlaneFrobeniusAudit (X : Boson 2) (A : ColorIndex 2) :
    Matrix.trace
      ((∑ t : Fin 4, originalHardyY pairedAlgebraData (planeLeft t) (planeRight t) X A).transpose *
        ∑ t : Fin 4, originalHardyY pairedAlgebraData (planeLeft t) (planeRight t) X A) =
      ∑ k : SpaceIndex,
        (if k = (8 : SpaceIndex) then (16 : ℝ) / 784 else 61 / 784) * (X (k,A))^2 :=
  originalHardyY_fourPlane_frobenius pairedAlgebraData X A

#print axioms pairedHardyYFourPlaneFrobeniusAudit
end
end FCP.BFSSP3AuxHardyG16FrobeniusIndependent
