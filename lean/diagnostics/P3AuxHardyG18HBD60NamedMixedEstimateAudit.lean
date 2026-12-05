import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60NamedMixedEstimate

/-! Independent paired mixed bound; use only the named scalar values. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60NamedMixedEstimateIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD39
open FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputs
open FCP.BFSSP3AuxHardyG18HBD60NamedMixedEstimate

theorem original_paired_named_mixed_le {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2)
    (hiso : OriginalRegulatedNinthAxisMoment ε f)
    (hJ : ∀ x : Boson 2,
      originalFourPlaneGeneratorValue pairedAlgebraData f x = (2 : ℂ) • f x) :
    2 * massValue hε f ≤
      8 * Real.sqrt (pairedAlgebraData.coreForm f * massValue hε f / 28) +
        2 * Real.sqrt (8 / 28 : ℝ) * massValue hε f := by
  have hs : 2 * massValue hε f + cutoffValue pairedAlgebraData ε f ≤
      8 * Real.sqrt (pairedAlgebraData.coreForm f * massValue hε f / 28) :=
    (diagonalValue_eq pairedAlgebraData hε f hJ).symm.le.trans
      (diagonalValue_le pairedAlgebraData hε f hiso)
  have hc := cutoffValue_abs_le pairedAlgebraData hε f hiso
  calc
    2 * massValue hε f ≤
        8 * Real.sqrt (pairedAlgebraData.coreForm f * massValue hε f / 28) -
          cutoffValue pairedAlgebraData ε f := le_sub_iff_add_le.mpr hs
    _ = 8 * Real.sqrt (pairedAlgebraData.coreForm f * massValue hε f / 28) +
          -cutoffValue pairedAlgebraData ε f := sub_eq_add_neg _ _
    _ ≤ _ := add_le_add (le_refl _) ((neg_le_abs _).trans hc)

#print axioms original_paired_named_mixed_le
end
end FCP.BFSSP3AuxHardyG18HBD60NamedMixedEstimateIndependent
