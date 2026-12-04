import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2BFSSSource48AllVectorFockCliffordSquareProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2BFSSSource48FockGammaSelfAdjointProbe
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.TDC1AOriginalGaugeUnitaryFull48GammaCovariance

/-!
ART-L0A: original source normalized Majorana plane witness.
This is the bounded Fock algebra prerequisite of the color-contracted readout.
The orthonormal pair is expressed by its three literal quadratic values.
No full epsilon contraction, physical multiplication operator, or spectral assertion.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace FCP.BFSSHPCARTL0A
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSS1V0
open FCP.BFSSS1V5
open FCP.BFSSSource48RealLinearGamma
open FCP.BFSSSource48AllVectorFockCliffordSquare
open FCP.BFSSSource48FockGammaSelfAdjoint
open FCP.BFSSTDC1AOriginalGaugeUnitaryFull48GammaCovariance

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- The actual normalized source Majorana plane observable, with its
positive imaginary coefficient. -/
def originalPlaneWitness (v w : Source48Vector) : Op :=
  Complex.I • (sourceGammaRealLinear v * sourceGammaRealLinear w)

private theorem unitSquare (v : Source48Vector)
    (hv : source48Quadratic v = 1) :
    sourceGammaRealLinear v * sourceGammaRealLinear v = (1 : Op) := by
  rw [sourceGammaRealLinear_sq, hv, one_smul]

/-- Polarization of the existing original all-vector square, restricted
to an orthonormal source pair. -/
theorem originalPlane_pair_anticommute (v w : Source48Vector)
    (hv : source48Quadratic v = 1) (hw : source48Quadratic w = 1)
    (hvw : source48Quadratic (v + w) = 2) :
    sourceGammaRealLinear v * sourceGammaRealLinear w +
      sourceGammaRealLinear w * sourceGammaRealLinear v = (0 : Op) := by
  let a : Op := sourceGammaRealLinear v
  let b : Op := sourceGammaRealLinear w
  have ha : a * a = 1 := unitSquare v hv
  have hb : b * b = 1 := unitSquare w hw
  have hab : (a + b) * (a + b) = (2 : ℝ) • (1 : Op) := by
    simpa only [map_add, hvw, a, b] using
      (sourceGammaRealLinear_sq (v + w))
  change a * b + b * a = 0
  calc
    a * b + b * a = (a + b) * (a + b) - a * a - b * b := by
      noncomm_ring
    _ = 0 := by
      rw [hab, ha, hb, two_smul]
      abel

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
    simp [Complex.star_def]
  rw [originalPlaneWitness, star_smul, star_mul,
    (sourceGammaRealLinear_selfAdjoint w).star_eq,
    (sourceGammaRealLinear_selfAdjoint v).star_eq, hi, hswap]
  simp

/-- The Hermitian plane observable is an involution, not merely a
scalar-normalized candidate. -/
theorem originalPlaneWitness_sq_one (v w : Source48Vector)
    (hv : source48Quadratic v = 1) (hw : source48Quadratic w = 1)
    (hvw : source48Quadratic (v + w) = 2) :
    originalPlaneWitness v w * originalPlaneWitness v w = (1 : Op) := by
  let a : Op := sourceGammaRealLinear v
  let b : Op := sourceGammaRealLinear w
  have ha : a * a = 1 := unitSquare v hv
  have hb : b * b = 1 := unitSquare w hw
  have hanti : a * b + b * a = 0 :=
    originalPlane_pair_anticommute v w hv hw hvw
  have hswap : b * a = -(a * b) := by
    apply (add_eq_zero_iff_eq_neg).mp
    rw [add_comm]
    exact hanti
  have hprod : (a * b) * (a * b) = - (1 : Op) := by
    calc
      (a * b) * (a * b) = a * (b * a) * b := by noncomm_ring
      _ = -(a * a) * (b * b) := by rw [hswap]; noncomm_ring
      _ = -(1 : Op) := by rw [ha, hb]; simp
  change (Complex.I • (a * b)) * (Complex.I • (a * b)) = 1
  rw [smul_mul_smul, Complex.I_mul_I, hprod]
  simp

/-- Both original source vectors transform under the actual G4E unitary.
This is covariance, not yet the color-contracted gauge invariance result. -/
theorem originalPlaneWitness_gauge_forward
    (q : GaugeGroup 2) (v w : Source48Vector) (ψ : Fermion 2) :
    FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom q
      (originalPlaneWitness v w ψ) =
    originalPlaneWitness
      ((FCP.BFSSSU2PhysicalDomainS1J.sourceRealMajoranaMatrix q).mulVec v)
      ((FCP.BFSSSU2PhysicalDomainS1J.sourceRealMajoranaMatrix q).mulVec w)
      (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom q ψ) := by
  change FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom q
      (Complex.I • (sourceGammaRealLinear v (sourceGammaRealLinear w ψ))) =
      Complex.I • (sourceGammaRealLinear
        ((FCP.BFSSSU2PhysicalDomainS1J.sourceRealMajoranaMatrix q).mulVec v)
        (sourceGammaRealLinear
          ((FCP.BFSSSU2PhysicalDomainS1J.sourceRealMajoranaMatrix q).mulVec w)
          (FCP.BFSSSU2GaugeG4E.fermionGaugeUnitaryHom q ψ)))
  rw [map_smul, originalGaugeUnitary_S1J_gamma_allVector_forward,
    originalGaugeUnitary_S1J_gamma_allVector_forward]

#print axioms originalPlane_pair_anticommute
#print axioms originalPlaneWitness_selfAdjoint
#print axioms originalPlaneWitness_sq_one
#print axioms originalPlaneWitness_gauge_forward

end
end FCP.BFSSHPCARTL0A
