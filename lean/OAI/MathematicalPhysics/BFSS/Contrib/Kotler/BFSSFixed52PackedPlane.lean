import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPackedCarrier
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD4PairedThetaConjugation

/-! Transport the original normalized Majorana plane generator to packed coefficients. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSMSYPackedCarrier FCP.BFSSMSYNormalizedToggle
open FCP.BFSSSource48NormalizedFockGamma FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD4
open FCP.BFSSP3M4LB1SOriginalSource48SkewMatrixFockBivector
open scoped BigOperators

/-- Both original normalized phases on the same packed occupation carrier. -/
def packedMajorana (p : Source48Label) (c : PackedCoordinates) : PackedCoordinates :=
  if p.2 = 0 then packedEvenAction p.1 c else packedOddAction p.1 c

attribute [local irreducible] pairedAlgebraData

theorem packedMajorana_intertwine (p : Source48Label) (c : PackedCoordinates) :
    packedCarrier (packedMajorana p c) = sourceNormalizedGamma p (packedCarrier c) := by
  obtain ⟨⟨a, B⟩, rfl⟩ := pairedLabelEquiv.surjective p
  obtain ⟨⟨j, s⟩, rfl⟩ := spinPairEquiv.symm.surjective a
  rw [normalized_paired_theta, pairedAlgebraData_theta]
  change packedCarrier (packedMajorana (pairedLabelEquiv (spinPairEquiv.symm (j, s), B)) c) =
    majoranaNormalization • pairedTheta (spinPairEquiv.symm (j, s)) B (packedCarrier c)
  by_cases hs : s = 0
  · subst s
    rw [pairedLabel_even]
    exact packedEvenIntertwine j B c
  · have hs1 : s = 1 := by
      apply Fin.ext
      have hne : s.val ≠ 0 := fun h => hs (Fin.ext h)
      change s.val = 1
      omega
    subst s
    rw [pairedLabel_odd]
    exact packedOddIntertwine j B c

#print axioms packedMajorana_intertwine

theorem packedMajorana_pair_intertwine (p q : Source48Label) (c : PackedCoordinates) :
    packedCarrier (packedMajorana p (packedMajorana q c)) =
      (sourceNormalizedGamma p * sourceNormalizedGamma q) (packedCarrier c) := by
  calc
    _ = sourceNormalizedGamma p (packedCarrier (packedMajorana q c)) :=
      packedMajorana_intertwine p (packedMajorana q c)
    _ = sourceNormalizedGamma p (sourceNormalizedGamma q (packedCarrier c)) :=
      congrArg (fun v : Fermion 2 => sourceNormalizedGamma p v) (packedMajorana_intertwine q c)
    _ = _ := rfl

#print axioms packedMajorana_pair_intertwine

/-- The identical coefficient matrix and quarter normalization, on packed coordinates. -/
def packedBivectorAction (A : Matrix Source48Label Source48Label ℝ)
    (c : PackedCoordinates) : PackedCoordinates :=
  ∑ p : Source48Label, ∑ q : Source48Label,
    ((A p q / 4 : ℝ) : ℂ) • packedMajorana p (packedMajorana q c)

private theorem evaluate_double_sum {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [Fintype ι] (w : ι → ι → ℝ) (T : ι → ι → V →L[ℂ] V) (v : V) :
    (∑ p : ι, ∑ q : ι, w p q • T p q) v =
      ∑ p : ι, ∑ q : ι, (w p q : ℂ) • T p q v := by
  let D : (V →L[ℂ] V) →L[ℂ] V := ContinuousLinearMap.apply ℂ V v
  change D (∑ p : ι, ∑ q : ι, w p q • T p q) = _
  rw [map_sum D]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_sum D]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Complex.coe_smul (w p q) (T p q), map_smul D]
  rfl

private theorem transfer_double_sum {V W ι : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] [Fintype ι] (L : V →ₗ[ℂ] W)
    (w : ι → ι → ℂ) (f : ι → ι → V) :
    L (∑ p : ι, ∑ q : ι, w p q • f p q) =
      ∑ p : ι, ∑ q : ι, w p q • L (f p q) := by
  simp only [map_sum, map_smul]

theorem packedBivector_intertwine (A : Matrix Source48Label Source48Label ℝ)
    (c : PackedCoordinates) :
    packedCarrier (packedBivectorAction A c) =
      originalSource48BivectorK A (packedCarrier c) := by
  calc
    _ = ∑ p : Source48Label, ∑ q : Source48Label,
        ((A p q / 4 : ℝ) : ℂ) • packedCarrier (packedMajorana p (packedMajorana q c)) :=
      transfer_double_sum packedCarrier.toLinearEquiv.toLinearMap
        (fun p q => ((A p q / 4 : ℝ) : ℂ)) (fun p q => packedMajorana p (packedMajorana q c))
    _ = ∑ p : Source48Label, ∑ q : Source48Label,
        ((A p q / 4 : ℝ) : ℂ) • (sourceNormalizedGamma p * sourceNormalizedGamma q) (packedCarrier c) := by
      simp only [packedMajorana_pair_intertwine]
    _ = _ :=
      (evaluate_double_sum (fun p q => A p q / 4)
        (fun p q => sourceNormalizedGamma p * sourceNormalizedGamma q) (packedCarrier c)).symm

#print axioms packedBivector_intertwine

end
end FCP.BFSSFixed52
