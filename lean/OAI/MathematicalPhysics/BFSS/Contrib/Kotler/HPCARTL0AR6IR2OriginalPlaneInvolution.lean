import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0AR6SOriginalPlaneSelfAdjoint

/-!
ART-L0A R6I R2: involution of the existing original Majorana plane witness.
Prove the identity on coefficient-independent actual Fock operators;
then bind the qualified original-source polarization and square.
No color contraction or physical multiplication operator asserted.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0AR6IR2
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V0
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSSource48AllVectorFockCliffordSquare
open FCP.BFSSHPCARTL0AR6P
open FCP.BFSSHPCARTL0AR6S

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- The concrete Fock carrier calculation is independent of source expressions. -/
theorem operatorPair_plane_sq_one (a b : Op)
    (ha : a * a = 1) (hb : b * b = 1)
    (hanti : a * b + b * a = 0) :
    (Complex.I • (a * b)) * (Complex.I • (a * b)) = (1 : Op) := by
  have hswap : b * a = -(a * b) := by
    apply (add_eq_zero_iff_eq_neg).mp
    rw [add_comm]
    exact hanti
  have hprod : (a * b) * (a * b) = -(1 : Op) := by
    calc
      (a * b) * (a * b) = a * (b * a) * b := by
        simp only [mul_assoc]
      _ = a * (-(a * b)) * b := by rw [hswap]
      _ = (-(a * (a * b))) * b := by
        have hcomp_neg : a * (-(a * b)) = -(a * (a * b)) := by
          change a ∘L (-(a ∘L b)) = -(a ∘L (a ∘L b))
          exact ContinuousLinearMap.comp_neg a (a ∘L b)
        rw [hcomp_neg]
      _ = -((a * (a * b)) * b) := by
        change (-(a ∘L (a ∘L b))) ∘L b = -((a ∘L (a ∘L b)) ∘L b)
        exact ContinuousLinearMap.neg_comp (a ∘L (a ∘L b)) b
      _ = -((a * a) * (b * b)) := by simp only [mul_assoc]
      _ = -(1 : Op) := by rw [ha, hb]; simp
  calc
    (Complex.I • (a * b)) * (Complex.I • (a * b)) =
        (Complex.I * Complex.I) • ((a * b) * (a * b)) := by
          rw [smul_mul_smul]
    _ = (-1 : ℂ) • (-(1 : Op)) := by rw [Complex.I_mul_I, hprod]
    _ = (1 : Op) := by simp

#print axioms operatorPair_plane_sq_one

set_option maxRecDepth 2048 in
/-- The same original witness defined and shown Hermitian in R6S squares to one. -/
theorem originalPlaneWitness_sq_one (v w : Source48Vector)
    (hv : source48Quadratic v = 1) (hw : source48Quadratic w = 1)
    (hvw : source48Quadratic (v + w) = 2) :
    originalPlaneWitness v w * originalPlaneWitness v w = (1 : Op) := by
  unfold originalPlaneWitness
  apply operatorPair_plane_sq_one
  · rw [sourceGammaRealLinear_sq, hv, one_smul]
  · rw [sourceGammaRealLinear_sq, hw, one_smul]
  · exact originalPlane_pair_anticommute v w hv hw hvw

#print axioms originalPlaneWitness_sq_one

end
end FCP.BFSSHPCARTL0AR6IR2
