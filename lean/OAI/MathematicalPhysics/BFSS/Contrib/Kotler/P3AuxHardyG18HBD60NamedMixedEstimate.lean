import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60NamedScalarInputs

/-! Compose the original mixed estimate using qualified named scalar inputs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60NamedMixedEstimate
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38
open FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD41
open FCP.BFSSP3AuxHardyG18HBD60BosonScalarInterface FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputs
open scoped BigOperators

def diagonalValue (M : AlgebraData 2) (ε : ℝ) (f : SmoothCore 2) : ℝ :=
  (∫ x, diagonalInput M ε f x ∂originalBosonMeasure).re

def cutoffValue (M : AlgebraData 2) (ε : ℝ) (f : SmoothCore 2) : ℝ :=
  (∫ x, cutoffInput M ε f x ∂originalBosonMeasure).re

theorem diagonalValue_eq (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2)
    (hJ : ∀ x : Boson 2, originalFourPlaneGeneratorValue M f x = (2 : ℂ) • f x) :
    diagonalValue M ε f = 2 * massValue hε f + cutoffValue M ε f :=
  original_boson_integrated_diagonal
    (diagonalInput M ε f) (cutoffInput M ε f) (massInput ε f) (massValue hε f)
    (diagonalInput_pointwise M ε f hJ) (massInput_integrable hε f)
    (cutoffInput_integrable M hε f) (massInput_integral_eq hε f)

#print axioms diagonalValue_eq

theorem diagonalValue_le (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2)
    (hiso : OriginalRegulatedNinthAxisMoment ε f) :
    diagonalValue M ε f ≤ 8 * Real.sqrt (M.coreForm f * massValue hε f / 28) := by
  calc
    diagonalValue M ε f = 2 * ∑ a : SpinIndex,
        (inner ℂ (coreToL2 (M.charge a f))
          (coreToL2 (originalRegulatedWeightedTau M hε a f))).re :=
      originalRegulatedWeightedAnticommutator_diagonal_re M hε f
    _ ≤ _ := originalRegulatedMixedChargeTau_le M hε f hiso

#print axioms diagonalValue_le

theorem cutoffValue_abs_le (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2)
    (hiso : OriginalRegulatedNinthAxisMoment ε f) :
    |cutoffValue M ε f| ≤ 2 * Real.sqrt (8 / 28 : ℝ) * massValue hε f :=
  originalRegulatedCutoffCorrection_integral_abs_re_le M hε f hiso

#print axioms cutoffValue_abs_le
end
end FCP.BFSSP3AuxHardyG18HBD60NamedMixedEstimate
