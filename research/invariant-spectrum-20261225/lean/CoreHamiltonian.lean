import PointwiseHamiltonian
import SingletWitness
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMasslessM1bOriginalRealFieldRestrictionConsumer
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMasslessM1cOriginalCoefficientDifferenceConsumer

/-! LOCAL CANDIDATE, not qualified. Obligation S1 for the paired model: on the gauge-invariant core the square of **each** charge is the Schrödinger operator, with the fermion field written out.

`Y x v = (i/√2) ∑ ε(A, C, D) x_{jD} γ^j_{αβ} θ_{αA} θ_{βC} v` -/
set_option autoImplicit false

namespace FCP.CoreHamiltonian
noncomputable section
open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

/-- The Schrödinger operator at a point. -/
def schrodinger (f : SmoothCore 2) (x : Boson 2) : Fermion 2 :=
  -(1 / 2 : ℝ) • (∑ p : SpaceIndex × ColorIndex 2, coordinateDerivative p.1 p.2 (coordinateDerivative p.1 p.2 f) x) + (M).deformedBosonicPotential 1 0 x • f x + (M).deformedFermionField 1 0 x (f x)

/-- **Every charge squares to the Schrödinger operator on the invariant core.** -/
theorem square_apply (α : SpinIndex) {f : SmoothCore 2} (hf : f ∈ (G).invariantCore) (x : Boson 2) : (M).charge α ((M).charge α f) x = schrodinger f x := by
  have h1 := FCP.PointwiseHamiltonian.averaged_square M f x
  have h2 : ∀ β, (M).charge β ((M).charge β f) = (M).charge α ((M).charge α f) := fun β => FCP.SingletWitness.square_eq β α hf
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
  unfold schrodinger
  rw [← h1, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-- The coefficients of the fermion field. -/
def freq (x : Boson 2) (r s : FrequencyIndex 2) : ℝ := -∑ j : SpaceIndex, ∑ C : ColorIndex 2, (M).structureConstant s.2 r.2 C * x (j, C) * (M).gamma j r.1 s.1

theorem freq_eq (x : Boson 2) (r s : FrequencyIndex 2) : FCP.BFSSMasslessM1a.masslessSourceFrequency M x r s = freq x r s := by
  rw [FCP.BFSSMasslessM1c.pairedOriginalMasslessFrequency_eq_sourceDifference]
  change (M).fermionCoefficient x r s - (M).fermionCoefficient 0 r s = _
  unfold AlgebraData.fermionCoefficient freq
  simp

/-- The fermion field, written out in the original generators. -/
theorem field_apply (x : Boson 2) (v : Fermion 2) :
    (M).deformedFermionField 1 0 x v = (Complex.I / 2) • ∑ r : FrequencyIndex 2, ∑ s : FrequencyIndex 2, (freq x r s : ℂ) • (M).theta r.1 r.2 ((M).theta s.1 s.2 v) := by
  rw [FCP.BFSSMasslessM1b.pairedOriginalMasslessFermionField_eq_quantized]
  change (M).quantizeFrequency _ v = _
  unfold AlgebraData.quantizeFrequency
  simp only [_root_.smul_apply, _root_.sum_apply, freq_eq, mul_apply_eq_comp]

#print axioms square_apply
#print axioms field_apply
end
end FCP.CoreHamiltonian
