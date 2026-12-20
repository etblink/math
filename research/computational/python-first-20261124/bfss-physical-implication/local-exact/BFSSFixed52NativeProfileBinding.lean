import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52GaussianProfile
import BFSSFixed52GaussianVolume

/-! FIXED52 O1, first part (owner option B): the native coordinates, sphere measure and Gaussian
profile coincide with the local chain's.

* `boson_eq`, `integral_transport`: the native `Boson 2 = EuclideanSpace ℝ (SpaceIndex ×
  ColorIndex 2)` is definitionally the local `Boson` (`colorDim 2 = 2² − 1 = 3`), with the same
  volume, so native integrals over the bosons are local integrals;
* `law_eq`: the native `profileSphereMeasure` (normalized surface measure on the unit sphere of
  `EuclideanSpace ℝ TrialColor`) is the local `law`;
* `profileQuadratic_eq`, `gaussianProfile_eq`: the native profile quadratic is the local `profile`,
  and the native `gaussianProfile (a, b) X = ∫ exp(−q/2) dμ` is the local `averaged a b X`
  (the factor 1/2 of the native exponent is the local one);
* `profile_product`: for widths `(a, b)` and `(c, b)`, the product of two native profiles is the
  local pair kernel `∫ exp(−xᵀ K(z) x) d(law × law)` with `K = pairMatrix a b c`.

The remaining O1 work concerns the trial's cores and charge field, not these objects. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52NativeProfileBinding

noncomputable section

open MeasureTheory
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume

open private sphereArea in FCP.BFSSFixed52.profileSphereMeasure
open private projectionSq in FCP.BFSSFixed52.profileQuadratic

theorem boson_eq : OAI.BFSSQuantum.Boson 2 = FCP.BFSSFixed52GaussianVolume.Boson := rfl

theorem integral_transport (f : FCP.BFSSFixed52GaussianVolume.Boson → ℝ) :
    (∫ X : OAI.BFSSQuantum.Boson 2, f X) = ∫ x : FCP.BFSSFixed52GaussianVolume.Boson, f x := rfl

theorem law_eq : (law : Measure Axis) = FCP.BFSSFixed52.profileSphereMeasure := rfl

theorem profileQuadratic_eq (a b : ℚ) (n : Axis) (X : OAI.BFSSQuantum.Boson 2) :
    FCP.BFSSFixed52.profileQuadratic (a, b) n (FCP.BFSSFixed52.trialCoordinates X) =
      profile a b n X := by
  simp only [FCP.BFSSFixed52.profileQuadratic, FCP.BFSSFixed52.invariantS, projectionSq, profile,
    FCP.BFSSFixed52.trialCoordinates]

theorem gaussianProfile_eq (a b : ℚ) (X : OAI.BFSSQuantum.Boson 2) :
    FCP.BFSSFixed52.gaussianProfile (a, b) X = averaged a b X := by
  unfold FCP.BFSSFixed52.gaussianProfile averaged
  rw [← law_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  simp only
  rw [profileQuadratic_eq]

theorem profile_product (a b c : ℚ) (X : OAI.BFSSQuantum.Boson 2) :
    FCP.BFSSFixed52.gaussianProfile (a, b) X * FCP.BFSSFixed52.gaussianProfile (c, b) X =
      ∫ z, kernel a b c z X ∂law.prod law := by
  rw [gaussianProfile_eq, gaussianProfile_eq, averaged, averaged, ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [kernel, ← Real.exp_add]
  congr 1
  ring

#print axioms boson_eq
#print axioms integral_transport
#print axioms law_eq
#print axioms gaussianProfile_eq
#print axioms profile_product

end

end FCP.BFSSFixed52NativeProfileBinding
