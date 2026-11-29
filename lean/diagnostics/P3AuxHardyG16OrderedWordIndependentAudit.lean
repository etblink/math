import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG16OrderedWordAdapter
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQF1OriginalNativeChargeForm

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG16OrderedWordIndependent
noncomputable section
open OAI OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyG16TripleSupportDiagnostic
open FCP.BFSSP3AuxHardyG2OriginalPlaneCoefficientTrace
open FCP.BFSSP3AuxHardyG16OrderedWordAdapter
open scoped BigOperators

theorem pairedOrderedTripleAudit (x : TripleLabel) :
    pairedAlgebraData.gamma x.1.2 *
      pairedAlgebraData.gamma (planeLeft x.1.1) *
      pairedAlgebraData.gamma (planeRight x.1.1) =
        OAI.BFSSGamma.word pairedAlgebraData.gamma (tripleSupport x) :=
  originalGamma_ordered_triple_word pairedAlgebraData x

theorem pairedHardyYWordAudit (t : Fin 4) (X : Boson 2) (A : ColorIndex 2) :
    originalHardyY pairedAlgebraData (planeLeft t) (planeRight t) X A =
      (1 / 16 : ℝ) •
        (X (planeLeft t, A) • OAI.BFSSGamma.word pairedAlgebraData.gamma {planeRight t} -
          X (planeRight t, A) • OAI.BFSSGamma.word pairedAlgebraData.gamma {planeLeft t}) +
      (1 / 56 : ℝ) •
        ∑ k ∈ Finset.univ.filter (fun k : SpaceIndex =>
          k ≠ planeLeft t ∧ k ≠ planeRight t),
          X (k, A) • OAI.BFSSGamma.word pairedAlgebraData.gamma {planeLeft t, planeRight t, k} :=
  originalHardyY_plane_word_expansion pairedAlgebraData t X A

#print axioms pairedOrderedTripleAudit
#print axioms pairedHardyYWordAudit
end
end FCP.BFSSP3AuxHardyG16OrderedWordIndependent
