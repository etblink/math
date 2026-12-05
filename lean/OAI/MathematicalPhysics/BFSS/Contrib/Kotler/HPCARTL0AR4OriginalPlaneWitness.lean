import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2BFSSSource48AllVectorFockCliffordSquareProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2BFSSSource48FockGammaSelfAdjointProbe

/-!
ART-L0A R4: original source normalized Majorana plane witness.
This is the bounded Fock algebra prerequisite of the color-contracted readout.
The orthonormal pair is expressed by its three literal quadratic values.
Gauge covariance is deferred to ART-L0B; no epsilon contraction, physical multiplication operator, or spectral assertion.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0AR4
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V0
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSSource48AllVectorFockCliffordSquare
open FCP.BFSSSource48FockGammaSelfAdjoint

-- Keep normalization and associativity reasoning outside the concrete
-- Hilbert-space carrier. The adapters below use the original operators.
private theorem anti_of_unit_squares {A : Type*} [Ring A] (a b : A)
    (ha : a * a = 1) (hb : b * b = 1)
    (hab : (a + b) * (a + b) = 1 + 1) :
    a * b + b * a = 0 := by
  calc
    a * b + b * a = (a + b) * (a + b) - a * a - b * b := by
      noncomm_ring
    _ = 0 := by rw [hab, ha, hb]; abel

private theorem product_square_neg_one {A : Type*} [Ring A] (a b : A)
    (ha : a * a = 1) (hb : b * b = 1)
    (hanti : a * b + b * a = 0) :
    (a * b) * (a * b) = -(1 : A) := by
  have hswap : b * a = -(a * b) := by
    apply (add_eq_zero_iff_eq_neg).mp
    rw [add_comm]
    exact hanti
  calc
    (a * b) * (a * b) = a * (b * a) * b := by noncomm_ring
    _ = -(a * a) * (b * b) := by rw [hswap]; noncomm_ring
    _ = -(1 : A) := by rw [ha, hb]; simp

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
      _ = (1 : Op) + 1 := by rw [one_smul, one_smul]
  exact anti_of_unit_squares (A := Op) (sourceGammaRealLinear v)
    (sourceGammaRealLinear w) (unitSquare v hv) (unitSquare w hw)
    (hscalar.trans htwo)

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
  have hprod : (sourceGammaRealLinear v * sourceGammaRealLinear w) *
      (sourceGammaRealLinear v * sourceGammaRealLinear w) = -(1 : Op) :=
    product_square_neg_one (A := Op) (sourceGammaRealLinear v) (sourceGammaRealLinear w)
      (unitSquare v hv) (unitSquare w hw)
      (originalPlane_pair_anticommute v w hv hw hvw)
  rw [originalPlaneWitness, smul_mul_smul, Complex.I_mul_I, hprod]
  simp

#print axioms originalPlane_pair_anticommute
#print axioms originalPlaneWitness_selfAdjoint
#print axioms originalPlaneWitness_sq_one

end
end FCP.BFSSHPCARTL0AR4
