import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2BFSSSource48AllVectorFockCliffordSquareProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2BFSSSource48FockGammaSelfAdjointProbe

/-!
ART-L0A R5: original source normalized Majorana plane witness.
This is the bounded Fock algebra prerequisite of the color-contracted readout.
The orthonormal pair is expressed by its three literal quadratic values.
Gauge covariance is deferred to ART-L0B; no epsilon contraction, physical multiplication operator, or spectral assertion.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0AR5
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V0
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSSource48AllVectorFockCliffordSquare
open FCP.BFSSSource48FockGammaSelfAdjoint

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- The actual normalized source Majorana plane observable, with its
positive imaginary coefficient. -/
def originalPlaneWitness (v w : Source48Vector) : Op :=
  Complex.I • (sourceGammaRealLinear v * sourceGammaRealLinear w)

private theorem unitSquare (v : Source48Vector)
    (hv : source48Quadratic v = 1) :
    sourceGammaRealLinear v * sourceGammaRealLinear v = (1 : Op) := by
  rw [sourceGammaRealLinear_sq, hv, one_smul]

set_option maxRecDepth 2048 in
/-- Polarization of the existing original all-vector square, restricted
to an orthonormal source pair. -/
theorem originalPlane_pair_anticommute (v w : Source48Vector)
    (hv : source48Quadratic v = 1) (hw : source48Quadratic w = 1)
    (hvw : source48Quadratic (v + w) = 2) :
    sourceGammaRealLinear v * sourceGammaRealLinear w +
      sourceGammaRealLinear w * sourceGammaRealLinear v = (0 : Op) := by
  have hscalar : (sourceGammaRealLinear v + sourceGammaRealLinear w) *
      (sourceGammaRealLinear v + sourceGammaRealLinear w) =
      (2 : ℝ) • (1 : Op) := by
    simpa only [map_add, hvw] using (sourceGammaRealLinear_sq (v + w))
  have htwo : (2 : ℝ) • (1 : Op) = (1 : Op) + 1 := by
    calc
      (2 : ℝ) • (1 : Op) = ((1 : ℝ) + 1) • (1 : Op) := by norm_num
      _ = (1 : ℝ) • (1 : Op) + (1 : ℝ) • (1 : Op) :=
        add_smul (1 : ℝ) 1 (1 : Op)
      _ = (1 : Op) + 1 := by simp only [one_smul]
  have hvv := unitSquare v hv
  have hww := unitSquare w hw
  calc
    sourceGammaRealLinear v * sourceGammaRealLinear w +
        sourceGammaRealLinear w * sourceGammaRealLinear v =
      (sourceGammaRealLinear v + sourceGammaRealLinear w) *
        (sourceGammaRealLinear v + sourceGammaRealLinear w) -
        sourceGammaRealLinear v * sourceGammaRealLinear v -
        sourceGammaRealLinear w * sourceGammaRealLinear w := by
          simp only [add_mul, mul_add]
          abel
    _ = 0 := by rw [hscalar, htwo, hvv, hww]; abel

/-- The plane observable is Hermitian on the original Fock Hilbert space. -/
theorem originalPlaneWitness_selfAdjoint (v w : Source48Vector)
    (hv : source48Quadratic v = 1) (hw : source48Quadratic w = 1)
    (hvw : source48Quadratic (v + w) = 2) :
    star (originalPlaneWitness v w) = originalPlaneWitness v w := by
  have hanti := originalPlane_pair_anticommute v w hv hw hvw
  have hswap : sourceGammaRealLinear w * sourceGammaRealLinear v =
      -(sourceGammaRealLinear v * sourceGammaRealLinear w) := by
    apply (add_eq_zero_iff_eq_neg).mp
    rw [add_comm]
    exact hanti
  have hi : star Complex.I = -Complex.I := by
    simp
  rw [originalPlaneWitness, star_smul, star_mul,
    (sourceGammaRealLinear_selfAdjoint w).star_eq,
    (sourceGammaRealLinear_selfAdjoint v).star_eq, hi, hswap]
  simp

set_option maxRecDepth 2048 in
/-- The Hermitian plane observable is an involution, not merely a
scalar-normalized candidate. -/
theorem originalPlaneWitness_sq_one (v w : Source48Vector)
    (hv : source48Quadratic v = 1) (hw : source48Quadratic w = 1)
    (hvw : source48Quadratic (v + w) = 2) :
    originalPlaneWitness v w * originalPlaneWitness v w = (1 : Op) := by
  have hvv := unitSquare v hv
  have hww := unitSquare w hw
  have hanti := originalPlane_pair_anticommute v w hv hw hvw
  have hswap : sourceGammaRealLinear w * sourceGammaRealLinear v =
      -(sourceGammaRealLinear v * sourceGammaRealLinear w) := by
    apply (add_eq_zero_iff_eq_neg).mp
    rw [add_comm]
    exact hanti
  have hprod : (sourceGammaRealLinear v * sourceGammaRealLinear w) *
      (sourceGammaRealLinear v * sourceGammaRealLinear w) = -(1 : Op) := by
    calc
      (sourceGammaRealLinear v * sourceGammaRealLinear w) *
          (sourceGammaRealLinear v * sourceGammaRealLinear w) =
        (sourceGammaRealLinear v *
          (sourceGammaRealLinear w * sourceGammaRealLinear v)) *
            sourceGammaRealLinear w := by simp only [mul_assoc]
      _ = -(sourceGammaRealLinear v * sourceGammaRealLinear v) *
          (sourceGammaRealLinear w * sourceGammaRealLinear w) := by
            rw [hswap]
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(1 : Op) := by rw [hvv, hww]; simp
  rw [originalPlaneWitness, smul_mul_smul, Complex.I_mul_I, hprod]
  simp

#print axioms originalPlane_pair_anticommute
#print axioms originalPlaneWitness_selfAdjoint
#print axioms originalPlaneWitness_sq_one

end
end FCP.BFSSHPCARTL0AR5
