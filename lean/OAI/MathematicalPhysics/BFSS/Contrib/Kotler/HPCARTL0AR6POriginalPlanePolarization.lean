import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2BFSSSource48AllVectorFockCliffordSquareProbe

/-!
ART-L0A R6P: one polarization atom. First prove identities on
coefficient-independent operators of the actual original Fock carrier.
Only then bind the original source Majorana map. No witness star or
square-one assembly at this gate.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0AR6P
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V0
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSSource48AllVectorFockCliffordSquare

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- The real scalar bridge, independent of the original vector expressions. -/
private theorem realTwo_smul (x : Op) :
    (2 : ℝ) • x = x + x := by
  calc
    (2 : ℝ) • x = ((1 : ℝ) + 1) • x := by norm_num
    _ = (1 : ℝ) • x + (1 : ℝ) • x := add_smul (1 : ℝ) 1 x
    _ = x + x := by simp only [one_smul]

/-- The exact concrete carrier, but no reducible Majorana expressions
inside the operator calculation. -/
theorem operatorPair_anticommute (a b : Op)
    (ha : a * a = 1) (hb : b * b = 1)
    (hs : (a + b) * (a + b) = (2 : ℝ) • (1 : Op)) :
    a * b + b * a = 0 := by
  have ht : (2 : ℝ) • (1 : Op) = (1 : Op) + 1 :=
    realTwo_smul (1 : Op)
  calc
    a * b + b * a = (a + b) * (a + b) - a * a - b * b := by
      simp only [add_mul, mul_add]
      abel
    _ = 0 := by
      rw [hs, ht, ha, hb]
      abel

#print axioms operatorPair_anticommute

/-- Single original-source binding. No generic ring instance
inference and no nested source-expression normalization. -/
set_option maxRecDepth 2048 in
theorem originalPlane_pair_anticommute (v w : Source48Vector)
    (hv : source48Quadratic v = 1) (hw : source48Quadratic w = 1)
    (hvw : source48Quadratic (v + w) = 2) :
    sourceGammaRealLinear v * sourceGammaRealLinear w +
      sourceGammaRealLinear w * sourceGammaRealLinear v = (0 : Op) := by
  apply operatorPair_anticommute
  · rw [sourceGammaRealLinear_sq, hv, one_smul]
  · rw [sourceGammaRealLinear_sq, hw, one_smul]
  · simpa only [map_add, hvw] using (sourceGammaRealLinear_sq (v + w))

#print axioms originalPlane_pair_anticommute

end
end FCP.BFSSHPCARTL0AR6P
