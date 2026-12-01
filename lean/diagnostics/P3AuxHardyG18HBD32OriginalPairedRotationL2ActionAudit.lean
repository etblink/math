import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD32PairedRotationL2Action

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD32Independent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxHardyG18HBD30 FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32
open scoped Matrix.Norms.L2Operator

theorem original_paired_rotation_continuous_words (v : FullL2 2) :
    Continuous (fun g : pairedCompactRotationGroup => pairedRotationL2 (g : RotationAmbient) v) ∧
      ∀ w : List PairedPlaneStep,
        pairedRotationL2 (pairedRotationWord w) v = pairedPlaneWordAction w v :=
  ⟨(pairedRotationL2_strongContinuous v).comp continuous_subtype_val,
    fun w => pairedRotationL2_word w v⟩

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

/-- The original graph average uses the concrete action with no orbit hypotheses from the caller. -/
theorem original_paired_rotation_graph_average
    [MeasurableSpace (↥pairedCompactRotationGroup)]
    [OpensMeasurableSpace (↥pairedCompactRotationGroup)]
    (μ : Measure (↥pairedCompactRotationGroup)) [IsProbabilityMeasure μ] (u : (H₀).domain) :
    ∃ v : (H₀).domain,
      (((v : P₀) : FullL2 2), ((H₀ v : P₀) : FullL2 2)) =
        ((∫ g, pairedRotationL2 (g : RotationAmbient) ((u : P₀) : FullL2 2) ∂μ),
          (∫ g, pairedRotationL2 (g : RotationAmbient) ((H₀ u : P₀) : FullL2 2) ∂μ)) := by
  let : CompactSpace (↥pairedCompactRotationGroup) := pairedCompactRotationGroup_compact
  exact pairedHamiltonian_average_of_word_limits μ
    (fun g v => pairedRotationL2 (g : RotationAmbient) v) u
    ((pairedRotationL2_strongContinuous _).comp continuous_subtype_val)
    ((pairedRotationL2_strongContinuous _).comp continuous_subtype_val)
    (fun g => pairedRotationL2_orbit_mem_wordClosure g _ _)

#print axioms original_paired_rotation_continuous_words
#print axioms original_paired_rotation_graph_average
end
end FCP.BFSSP3AuxHardyG18HBD32Independent
