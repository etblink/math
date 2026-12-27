import OddAverage
import GaugeHalfTurn
import CoreEstimate
import FrameField

/-! LOCAL CANDIDATE, not qualified. Obligation D3 of `PROOF_OBLIGATION_ODD` for the original paired SU(2) model and the frozen direction 8.

Smooth core functions of type `(ℓ,0,0,0)`, `ℓ` odd, invariant under the colour half-turns that reverse the frozen colour, have no component in the lowest frozen level, for every value of the coordinates along the frozen direction. With `SliceGap` their frozen energy is at least `√2 r / 2C`. Nothing here about the spectrum. -/
set_option autoImplicit false
set_option maxRecDepth 8192

namespace FCP.CoreGenerator
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.GaussianGap FCP.FibreGap FCP.SliceGap FCP.SliceBound FCP.HalfTurnPhase FCP.SliceTurn FCP.OddAverage FCP.WeightRestriction FCP.LightInvariants FCP.LevelSymmetry
open FCP.SliceTypeBound (rot rot_eq)

section Generator
variable (A : AlgebraData 2)

/-- The orbital part. -/
theorem orbital (i j : Fin 9) (f : SmoothCore 2) (x : B) : fderiv ℝ (f : B → Fermion 2) x (field i j x) = ∑ a : Fin 3, ((x (i, a) : ℂ) • coordinateDerivative j a f x - (x (j, a) : ℂ) • coordinateDerivative i a f x) := by
  rw [field_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sub, map_smul, map_smul, coordinateDerivative_apply, coordinateDerivative_apply, Complex.coe_smul, Complex.coe_smul]

theorem collect {ι : Type*} [Fintype ι] {F : Type*} [AddCommGroup F] [Module ℂ F] (c : Fin 3) (t : ι → ι → ℂ) (T : Fin 3 → ι → ι → F) :
    (1 / 8 : ℂ) • ((∑ β, ∑ β', t β β' • (2 : ℂ) • T (c.succAbove 0) β β') + (∑ β, ∑ β', t β β' • (2 : ℂ) • T (c.succAbove 1) β β') + ∑ β, ∑ β', t β β' • (2 : ℂ) • T c β β') = (1 / 4 : ℂ) • ∑ β, ∑ β', ∑ a, t β β' • T a β β' := by
  have h : ∀ a, ∑ β, ∑ β', t β β' • (2 : ℂ) • T a β β' = (2 : ℂ) • ∑ β, ∑ β', t β β' • T a β β' := fun a => by simp only [smul_comm _ (2 : ℂ), ← Finset.smul_sum]
  have g : ∑ β, ∑ β', ∑ a, t β β' • T a β β' = ∑ a, ∑ β, ∑ β', t β β' • T a β β' := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 3))]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
  rw [h, h, h, g, Fin.sum_univ_succAbove _ c, Fin.sum_univ_two]
  module

theorem fibre_abstract {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (θ : Fin 16 → Fin 3 → F →L[ℂ] F) (c : Fin 3) (i j : Fin 9) (y : F) :
    Q θ c i j y = (1 / 4 : ℂ) • ∑ β, ∑ β', ∑ a : Fin 3, (((FCP.BFSSGamma9.gamma i * FCP.BFSSGamma9.gamma j) β β' : ℝ) : ℂ) • θ β a (θ β' a y) := by
  have h1 : ∀ a : Fin 3, biv (lin (fam θ a)) i j y = ∑ β, ∑ β', (((FCP.BFSSGamma9.gamma i * FCP.BFSSGamma9.gamma j) β β' : ℝ) : ℂ) • (2 : ℂ) • θ β a (θ β' a y) := fun a => by
    unfold biv
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun β' _ => ?_
    exact congrArg _ (fam_mul a a β β' y)
  change (1 / 8 : ℂ) • (biv (lin (fam θ (c.succAbove 0))) i j y + biv (lin (fam θ (c.succAbove 1))) i j y + biv (lin (fam θ c)) i j y) = _
  rw [h1, h1, h1]
  exact collect c _ fun a β β' => θ β a (θ β' a y)

theorem fiber_apply {N : ℕ} (A : AlgebraData N) (i j : Fin 9) (y : Fermion N) : FCP.CoreEstimate.fiberQuadratic A i j y = ∑ β, ∑ β', ∑ a, (((A.gamma i * A.gamma j) β β' : ℝ) : ℂ) • A.theta β a (A.theta β' a y) := by
  simp only [FCP.CoreEstimate.fiberQuadratic, _root_.sum_apply, IsSMulApply.smul_apply]
  rfl

/-- The fermion part of the generator is a quarter of the bilinear of the original `θ`. -/
theorem fibre (hg : ∀ i, A.gamma i = FCP.BFSSGamma9.gamma i) (c : Fin 3) (i j : Fin 9) (y : Fermion 2) : Q A.theta c i j y = (1 / 4 : ℂ) • FCP.CoreEstimate.fiberQuadratic A i j y := by
  refine (fibre_abstract A.theta c i j y).trans (congrArg _ ?_)
  rw [fiber_apply, hg, hg]
  rfl

/-- **`gen` is `i` times the original rotation generator.** -/
theorem gen_eq (hg : ∀ i, A.gamma i = FCP.BFSSGamma9.gamma i) (c : Fin 3) {i j : Fin 9} (hij : i ≠ j) (f : SmoothCore 2) (x : B) : gen A.theta c i j f x = Complex.I • rot A i j f x := by
  unfold gen
  rw [orbital, fibre A hg, rot_eq A hij, FCP.CoreEstimate.rotation_apply, smul_sub, smul_smul, smul_smul]
  have e1 : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have e2 : Complex.I * (Complex.I / 4) = -(1 / 4) := by rw [← mul_div_assoc, Complex.I_mul_I]; ring
  rw [e1, e2, one_smul, neg_smul, sub_neg_eq_add]
  rfl
end Generator

#print axioms gen_eq
end
end FCP.CoreGenerator
