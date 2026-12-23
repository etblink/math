import RotationalEnergyBound
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSP2C0OriginalPauliPotentialBinding
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

/-! LOCAL CANDIDATE, not qualified. The rotational bound for the original SU(2) BFSS potential.

`pairedAlgebraData.deformedBosonicPotential 1 0` is the massless source potential that multiplies `‖f x‖²` in the
source identity `averaged_core_energy`, whose kinetic term is `½ Σ ‖∂ f‖²`; hence the classical symbol
`½ Σ ‖p a‖² + V x`. The donor `deformedBosonicPotential_one_zero_eq_wedge` supplies the Pauli normalisation. -/
set_option autoImplicit false

namespace FCP.RotationalSourceBinding
noncomputable section
open OAI.BFSSQuantum FCP.RotationalEnergyBound
open scoped RealInnerProductSpace

/-- Colour `a` of a source configuration, as a spatial vector. -/
def colourVector (X : Boson 2) (a : Fin 3) : EuclideanSpace ℝ (Fin 9) := WithLp.toLp 2 fun i => X (i, a)

theorem sum_pairs (F : Fin 9 → Fin 9 → ℝ) (hs : ∀ i j, F i j = F j i) (h0 : ∀ i, F i i = 0) :
    ∑ p : OAI.BFSSGamma.SpatialPair, F p.1.1 p.1.2 = 1 / 2 * ∑ i, ∑ j, F i j := by
  have h1 : ∑ p : OAI.BFSSGamma.SpatialPair, F p.1.1 p.1.2 =
      ∑ p : Fin 9 × Fin 9, if p.1 < p.2 then F p.1 p.2 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun p : Fin 9 × Fin 9 => p.1 < p.2) _ (by simp) (fun p => F p.1 p.2)).symm
  rw [h1, Fintype.sum_prod_type]
  have h2 : ∑ i, ∑ j, F i j = ∑ i, ∑ j, ((if i < j then F i j else 0) + (if j < i then F i j else 0)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · simp [h, h0]
    · simp [h, h.not_gt]
  have h3 : ∑ i, ∑ j, (if j < i then F i j else 0) = ∑ i, ∑ j, (if i < j then F i j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  simp only [h2, Finset.sum_add_distrib, h3]
  ring

theorem source_potential (X : Boson 2) :
    FCP.BFSSSU2GaugeG1A.pairedAlgebraData.deformedBosonicPotential 1 0 X = potential (colourVector X) := by
  rw [FCP.BFSSSU2.deformedBosonicPotential_one_zero_eq_wedge FCP.BFSSSU2GaugeG1A.pairedAlgebraData
    (fun a => FCP.BFSSSU2Full.concreteAlgebraData_color a) X]
  rw [sum_pairs (fun i j => FCP.BFSSSU2.colorWedgeSquared (fun a : Fin 3 => X (i, a)) (fun a : Fin 3 => X (j, a)))
    (fun i j => by simp only [FCP.BFSSSU2.colorWedgeSquared]; ring)
    (fun i => by simp only [FCP.BFSSSU2.colorWedgeSquared]; ring), potential]
  rfl

/-- **Source form.** `√2 r (λ₂ + λ₃) ≤ ½ |P|² + V(X)` for the original massless SU(2) potential. -/
theorem source_rotational_bound (X P : Boson 2) {e f : Fin 3 → EuclideanSpace ℝ (Fin 9)} {lam : Fin 3 → ℝ}
    (h : NormalForm (colourVector X) (colourVector P) e f lam) (n : Fin 3 → ℝ) (hn : ∑ a, n a ^ 2 = 1)
    (h1 : lam 1 ≤ lam 0) (h2 : lam 2 ≤ lam 1) :
    Real.sqrt 2 * ‖∑ b, n b • colourVector X b‖ * (lam 1 + lam 2) ≤
      1 / 2 * ‖P‖ ^ 2 + FCP.BFSSSU2GaugeG1A.pairedAlgebraData.deformedBosonicPotential 1 0 X := by
  have hP : ‖P‖ ^ 2 = ∑ a, ‖colourVector P a‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [source_potential, hP]
  exact rotational_bound_three h n hn h1 h2

#print axioms source_potential
#print axioms source_rotational_bound

end
end FCP.RotationalSourceBinding
