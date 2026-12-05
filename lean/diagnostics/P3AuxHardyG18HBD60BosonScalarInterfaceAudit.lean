import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60BosonScalarInterface

/-! Independently consume the original-measure scalar interface with literal volume and real bounds. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60BosonScalarInterfaceIndependent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD60BosonScalarInterface

theorem original_boson_scalar_mixed_le
    (t c : Boson 2 → ℂ) (m : Boson 2 → ℝ) (A B D : ℝ)
    (hp : ∀ x, t x = ((2 * m x : ℝ) : ℂ) + c x)
    (hm : Integrable m (volume : Measure (Boson 2)))
    (hc : Integrable c (volume : Measure (Boson 2)))
    (hA : (∫ x : Boson 2, m x) = A)
    (hB : (∫ x : Boson 2, t x).re ≤ B)
    (hD : |(∫ x : Boson 2, c x).re| ≤ D) :
    2 * A ≤ B + D := by
  have hdiag : (∫ x : Boson 2, t x).re =
      2 * A + (∫ x : Boson 2, c x).re :=
    original_boson_integrated_diagonal t c m A hp hm hc hA
  have hsum : 2 * A + (∫ x : Boson 2, c x).re ≤ B := hdiag.symm.le.trans hB
  calc
    2 * A ≤ B - (∫ x : Boson 2, c x).re := le_sub_iff_add_le.mpr hsum
    _ = B + -(∫ x : Boson 2, c x).re := sub_eq_add_neg _ _
    _ ≤ B + D := add_le_add (le_refl B) ((neg_le_abs _).trans hD)

#print axioms original_boson_scalar_mixed_le
end
end FCP.BFSSP3AuxHardyG18HBD60BosonScalarInterfaceIndependent
