import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG4K9DSourcePotentialMultiplierProbe

/-! LOCAL CANDIDATE, not qualified. Obligation S1: the average of the sixteen squared charges at a point.

For every `N`, every core function `f` and every point `x`, with the original charges,
`(1/16) ∑_α Q_α (Q_α f) x = - (1/2) ∑_p ∂_p ∂_p f x + V x • f x + Y x (f x)`,
`V` the original potential and `Y` the original fermion field, both at the undeformed parameters `(1, 0)`. No gauge invariance is used: the gauge terms cancel in the average. -/
set_option autoImplicit false

namespace FCP.PointwiseHamiltonian
noncomputable section
open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData

variable {N : ℕ} (M : AlgebraData N)

/-- The kinetic part of the charge on core functions. -/
def kin (α : SpinIndex) : SmoothCore N →ₗ[ℝ] SmoothCore N := MixedEnergy.firstOrder (M.kineticSkewSymbol α)

/-- The potential part of the charge on core functions. -/
def pot (α : SpinIndex) : SmoothCore N →ₗ[ℝ] SmoothCore N := MixedEnergy.field (M.deformedRealField 1 0 α) (M.deformedRealField_contDiff 1 0 α)

theorem charge_split (α : SpinIndex) (f : SmoothCore N) : M.charge α f = kin M α f + pot M α f := (FCP.BFSSSU2GaugeG4K9D.sourceUnconditionalCoreCharge_equal M α f).symm

theorem derivative_smul (α : SpinIndex) (c : ℂ) (f : SmoothCore N) : BFSSKinetic.kineticDerivative (M.kineticSymbol α) (c • f) = c • BFSSKinetic.kineticDerivative (M.kineticSymbol α) f := by
  ext x : 1
  change BFSSKinetic.kineticDerivative (M.kineticSymbol α) (c • f) x = c • BFSSKinetic.kineticDerivative (M.kineticSymbol α) f x
  rw [M.kineticDerivative_pointwise, M.kineticDerivative_pointwise]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun β _ => ?_
  have h : coordinateDerivative i A (c • f) x = c • coordinateDerivative i A f x := by rw [map_smul]; rfl
  rw [h, map_smul, smul_comm]

/-- The kinetic part squares to half the negative Laplacian, for each charge. -/
theorem kin_square (α : SpinIndex) (f : SmoothCore N) (x : Boson N) :
    kin M α (kin M α f) x = -(1 / 2 : ℝ) • ∑ p : SpaceIndex × ColorIndex N, coordinateDerivative p.1 p.2 (coordinateDerivative p.1 p.2 f) x := by
  let D := BFSSKinetic.kineticDerivative (M.kineticSymbol α)
  have h1 : kin M α (kin M α f) = -(D (D f)) := by
    unfold kin
    rw [M.kineticSkewCore_eq, M.kineticSkewCore_eq, derivative_smul, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
  have h2 := BFSSKinetic.kineticDerivative_twice (M.kineticSymbol α) (M.kineticSymbol_CAR α) f
  have h3 : D (D f) x + D (D f) x = ∑ p : SpaceIndex × ColorIndex N, coordinateDerivative p.1 p.2 (coordinateDerivative p.1 p.2 f) x := by
    have h4 := congrArg (fun g : SmoothCore N => g x) h2
    simp only [_root_.sum_apply] at h4
    exact h4
  rw [h1, ← h3]
  change -(D (D f) x) = _
  module

/-- The squares of the potential parts sum to `16 V`. -/
theorem pot_square (f : SmoothCore N) (x : Boson N) : ∑ α, pot M α (pot M α f) x = (16 * M.deformedBosonicPotential 1 0 x) • f x := by
  have h1 : ∀ α, pot M α (pot M α f) x = ((1 / 2 : ℝ) * ∑ p : FermionIndex N, M.deformedPotentialCoefficients 1 0 x α p ^ 2) • f x := fun α => by
    have h2 := congrArg (fun T : Fermion N →L[ℂ] Fermion N => T (f x)) (M.cliffordLinear_sq (M.deformedPotentialCoefficients 1 0 x α))
    change M.deformedPotentialMultiplier 1 0 x α (M.deformedPotentialMultiplier 1 0 x α (f x)) = _
    refine Eq.trans h2 ?_
    rw [← Complex.ofReal_mul]
    exact Complex.coe_smul _ (f x)
  simp only [h1, ← Finset.sum_smul, ← Finset.mul_sum, M.deformedPotentialCoefficients_total]
  congr 1; ring

/-- The mixed terms are the original fermion field. No derivative of `f` survives the sum over the charges. -/
theorem mixed (f : SmoothCore N) (x : Boson N) : ∑ α, (kin M α (pot M α f) + pot M α (kin M α f)) x = (16 : ℝ) • M.deformedFermionField 1 0 x (f x) := by
  have h1 := MixedEnergy.remainderCore_apply (M.kineticSkewSymbol) (M.deformedRealField 1 0) (M.deformedRealField_contDiff 1 0) (M.deformedRealField_anticommutator 1 0) f x
  have h2 : MixedEnergy.remainderCore (M.kineticSkewSymbol) (M.deformedRealField 1 0) (M.deformedRealField_contDiff 1 0) f x = ∑ α, (kin M α (pot M α f) + pot M α (kin M α f)) x := by
    unfold MixedEnergy.remainderCore; rw [_root_.sum_apply]; rfl
  rw [← h2, h1]
  change _ = (16 : ℝ) • ((1 / 16 : ℝ) • MixedEnergy.remainderField (M.kineticSkewSymbol) (M.deformedRealField 1 0) x) (f x)
  rw [_root_.smul_apply, smul_smul]; norm_num

/-- **The pointwise Hamiltonian.** -/
theorem averaged_square (f : SmoothCore N) (x : Boson N) :
    (1 / 16 : ℝ) • ∑ α, M.charge α (M.charge α f) x =
      -(1 / 2 : ℝ) • (∑ p : SpaceIndex × ColorIndex N, coordinateDerivative p.1 p.2 (coordinateDerivative p.1 p.2 f) x) + M.deformedBosonicPotential 1 0 x • f x + M.deformedFermionField 1 0 x (f x) := by
  have h1 : ∀ α, M.charge α (M.charge α f) x = kin M α (kin M α f) x + (kin M α (pot M α f) + pot M α (kin M α f)) x + pot M α (pot M α f) x := fun α => by
    rw [charge_split, charge_split, map_add, map_add]
    change (kin M α (kin M α f) x + kin M α (pot M α f) x) + (pot M α (kin M α f) x + pot M α (pot M α f) x) = kin M α (kin M α f) x + (kin M α (pot M α f) x + pot M α (kin M α f) x) + pot M α (pot M α f) x
    abel
  simp only [h1, Finset.sum_add_distrib, mixed, pot_square, kin_square, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

#print axioms averaged_square
end
end FCP.PointwiseHamiltonian
