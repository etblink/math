import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQE0b0WeightedSquareTransport

/-! LOCAL CANDIDATE, not qualified. The mixed supercharge anticommutators on the original physical smooth core.

The qualified `weightedSquarePoint` (CSQ-E0b0, run 45491739968) says `Q_w² = Q_z²` on the gauge-invariant smooth core
for real spinors of equal norm. With `w = e_a + e_b`, `z = e_a - e_b` this is `2 (Q_a Q_b + Q_b Q_a) = 0`.
A core statement: no closed-domain, eigenspace or representation conclusion is drawn here. -/
set_option autoImplicit false

namespace FCP.MixedAnticommutators
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6G2 FCP.BFSSSU2PhysicalDomainL6G3 FCP.BFSSCSQE0a

/-- Finite selector for `e_a + c e_b`, before any operator is specialised. -/
theorem pair_sum {V : Type*} [AddCommGroup V] [Module ℂ V] (A : SpinIndex → V) (a b : SpinIndex) (c : ℝ) :
    (∑ i : SpinIndex, ((basisSpinor a i + c * basisSpinor b i : ℝ) : ℂ) • A i) = A a + (c : ℂ) • A b := by
  have h : ∀ i, ((basisSpinor a i + c * basisSpinor b i : ℝ) : ℂ) • A i =
      (basisSpinor a i : ℂ) • A i + (c : ℂ) • ((basisSpinor b i : ℂ) • A i) := fun i => by
    rw [Complex.ofReal_add, Complex.ofReal_mul, add_smul, mul_smul]
  simp only [h, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [basisWeightedSum, basisWeightedSum]

/-- Linear maps of the smooth core, in the form used by `AlgebraData.charge`. -/
abbrev CoreMap := SmoothCore 2 →ₗ[ℂ] SmoothCore 2

theorem charge_pair (M : AlgebraData 2) (a b : SpinIndex) (c : ℝ) :
    sourceAllSpinorCharge M (fun i => basisSpinor a i + c * basisSpinor b i) = M.charge a + (c : ℂ) • M.charge b := by
  unfold sourceAllSpinorCharge
  exact pair_sum M.charge a b c

/-- The charge of `e_a + c e_b`, applied to a core vector. -/
theorem charge_pair_apply (M : AlgebraData 2) (a b : SpinIndex) (c : ℝ) (g : SmoothCore 2) :
    sourceAllSpinorCharge M (fun i => basisSpinor a i + c * basisSpinor b i) g =
      M.charge a g + (c : ℂ) • M.charge b g :=
  (congrArg (fun T : CoreMap => T g) (charge_pair M a b c)).trans rfl

/-- Polarisation for two additive maps of any complex vector space. -/
theorem polarise {V : Type*} [AddCommGroup V] [Module ℂ V] (A B : V →ₗ[ℂ] V) (P N : V → V) (g : V)
    (hP : ∀ v, P v = A v + ((1 : ℝ) : ℂ) • B v) (hN : ∀ v, N v = A v + ((-1 : ℝ) : ℂ) • B v)
    (h : P (P g) = N (N g)) : A (B g) + B (A g) = 0 := by
  rw [hP, hP, hN, hN] at h
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul, map_add, map_neg] at h
  have h4 : (2 : ℂ) • (A (B g) + B (A g)) = 0 := by
    rw [← sub_eq_zero] at h
    rw [← h]
    module
  exact (smul_eq_zero.mp h4).resolve_left two_ne_zero

theorem norm_pair {a b : SpinIndex} (hab : a ≠ b) :
    spinorSquareNorm (fun i => basisSpinor a i + 1 * basisSpinor b i) =
      spinorSquareNorm (fun i => basisSpinor a i + (-1) * basisSpinor b i) := by
  unfold spinorSquareNorm
  refine Finset.sum_congr rfl fun i _ => ?_
  have : basisSpinor a i * basisSpinor b i = 0 := by
    unfold basisSpinor
    by_cases h1 : i = a
    · have : i ≠ b := fun h => hab (h1.symm.trans h)
      simp [this]
    · simp [h1]
  linear_combination 4 * this

/-- For any algebra data and core vector on which the weighted squares depend only on the spinor norm. -/
theorem mixed_of_weighted (M : AlgebraData 2) (g : SmoothCore 2)
    (h : ∀ w z : SpinIndex → ℝ, spinorSquareNorm w = spinorSquareNorm z →
      sourceAllSpinorCharge M w (sourceAllSpinorCharge M w g) = sourceAllSpinorCharge M z (sourceAllSpinorCharge M z g))
    {a b : SpinIndex} (hab : a ≠ b) : M.charge a (M.charge b g) + M.charge b (M.charge a g) = 0 :=
  polarise (V := SmoothCore 2) (M.charge a) (M.charge b)
    (sourceAllSpinorCharge M (fun i => basisSpinor a i + 1 * basisSpinor b i))
    (sourceAllSpinorCharge M (fun i => basisSpinor a i + (-1) * basisSpinor b i)) g
    (charge_pair_apply M a b 1) (charge_pair_apply M a b (-1)) (h _ _ (norm_pair hab))

/-- Pointwise equality of two squares, for abstract core endomorphisms. -/
theorem square_ext (T S : SourceEnd 2) (g : SmoothCore 2) (h : ∀ x : Boson 2, ((T * T) g) x = ((S * S) g) x) :
    T (T g) = S (S g) := DFunLike.ext _ _ h

/-- `(Q_a Q_b + Q_b Q_a) f = 0` for `a ≠ b` on the original gauge-invariant smooth core. -/
theorem mixed_anticommutator {a b : SpinIndex} (hab : a ≠ b) (f : pairedGaugeData.invariantCore) :
    pairedAlgebraData.charge a (pairedAlgebraData.charge b f.val) +
      pairedAlgebraData.charge b (pairedAlgebraData.charge a f.val) = 0 :=
  mixed_of_weighted pairedAlgebraData f.val
    (fun w z hn => square_ext (sourceAllSpinorCharge pairedAlgebraData w) (sourceAllSpinorCharge pairedAlgebraData z)
      f.val (FCP.BFSSCSQE0b0.weightedSquarePoint w z hn f)) hab

#print axioms mixed_of_weighted
#print axioms mixed_anticommutator

end
end FCP.MixedAnticommutators
