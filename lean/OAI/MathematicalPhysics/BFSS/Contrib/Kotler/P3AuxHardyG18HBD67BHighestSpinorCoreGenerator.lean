import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD37RegulatedAnticommutator
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD66CInfinitesimalNonStarCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD67AFourPlaneHighestSpinor

/-! Bind the highest spinor contraction to the literal four-plane smooth-core generator. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD67B
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic FCP.BFSSP3AuxHardyG18HBD37
open FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD66B FCP.BFSSP3AuxHardyG18HBD66C
open FCP.BFSSP3AuxHardyG18HBD67A
open scoped BigOperators Matrix

attribute [local irreducible] pairedAlgebraData pairedTheta coordinateDerivative fourPlaneHighestSpinor

private theorem basis_sum_coordinate (X : Boson 2) (m l k : SpaceIndex) (C : ColorIndex 2) :
    (∑ B : ColorIndex 2, X (m, B) • EuclideanSpace.single (l, B) 1 : Boson 2) (k, C) =
      if k = l then X (m, C) else 0 := by
  let e : Boson 2 →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : SpaceIndex × ColorIndex 2 => ℝ) (k, C)
  change e (∑ B : ColorIndex 2, X (m, B) • EuclideanSpace.single (l, B) 1) = _
  rw [map_sum]
  change (∑ B : ColorIndex 2, (X (m, B) • EuclideanSpace.single (l, B) 1 : Boson 2) (k, C)) = _
  simp only [PiLp.smul_apply, PiLp.single_apply, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases he : k = l <;> simp [he]

private theorem orbitalVelocity_basis_sum (i j : SpaceIndex) (hij : i ≠ j) (X : Boson 2) :
    nonStarOrbitalVelocity i j X = ∑ B : ColorIndex 2,
      (X (i, B) • EuclideanSpace.single (j, B) 1 - X (j, B) • EuclideanSpace.single (i, B) 1) := by
  rw [Finset.sum_sub_distrib]
  apply PiLp.ext
  rintro ⟨k, C⟩
  change (if k = i then -X (j, C) else if k = j then X (i, C) else 0) = _
  rw [PiLp.sub_apply, basis_sum_coordinate X i j k C, basis_sum_coordinate X j i k C]
  by_cases hi : k = i
  · subst k
    simp [hij]
  · simp [hi]

theorem nonStarOrbitalDerivative_eq_coordinateSum (i j : SpaceIndex) (hij : i ≠ j)
    (f : SmoothCore 2) (X : Boson 2) :
    fderiv ℝ (f : Boson 2 → Fermion 2) X (nonStarOrbitalVelocity i j X) =
      ∑ B : ColorIndex 2, ((X (i, B) : ℂ) • coordinateDerivative j B f X -
        (X (j, B) : ℂ) • coordinateDerivative i B f X) := by
  rw [orbitalVelocity_basis_sum i j hij X]
  simp only [map_sum, map_sub, map_smul, coordinateDerivative_apply, Complex.coe_smul]

#print axioms nonStarOrbitalDerivative_eq_coordinateSum

private def evalAt (X : Boson 2) : SmoothCore 2 →ₗ[ℂ] Fermion 2 where
  toFun f := f X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evalAt_apply (X : Boson 2) (f : SmoothCore 2) : evalAt X f = f X := rfl

attribute [local irreducible] evalAt

private theorem coreCombination_apply (η : SpinIndex → SmoothCore 2) (w : SpinIndex → ℂ)
    (X : Boson 2) : (∑ a : SpinIndex, w a • η a) X = ∑ a : SpinIndex, w a • η a X := by
  calc
    _ = evalAt X (∑ a : SpinIndex, w a • η a) := (evalAt_apply X _).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_smul, evalAt_apply]

private def planeAt (i j : SpaceIndex) (X : Boson 2) : SmoothCore 2 →ₗ[ℂ] Fermion 2 :=
  (originalColorQuadratic (Matrix.of fun b d =>
    pairedAlgebraData.sourceSpinPlaneGenerator i j b d / 2)).toLinearMap.comp (evalAt X) +
    ∑ B : ColorIndex 2, ((X (i, B) : ℂ) • (evalAt X).comp (coordinateDerivative j B) -
      (X (j, B) : ℂ) • (evalAt X).comp (coordinateDerivative i B))

private theorem planeAt_apply (i j : SpaceIndex) (X : Boson 2) (f : SmoothCore 2) :
    planeAt i j X f = originalColorQuadratic (Matrix.of fun b d =>
      pairedAlgebraData.sourceSpinPlaneGenerator i j b d / 2) (f X) +
        ∑ B : ColorIndex 2, ((X (i, B) : ℂ) • coordinateDerivative j B f X -
          (X (j, B) : ℂ) • coordinateDerivative i B f X) := by
  simp only [planeAt, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, evalAt_apply]

attribute [local irreducible] planeAt

private theorem sourceFock_apply (i j : SpaceIndex) (hij : i ≠ j) (v : Fermion 2) :
    originalColorQuadratic (Matrix.of fun b d =>
        pairedAlgebraData.sourceSpinPlaneGenerator i j b d / 2) v =
      ∑ B : ColorIndex 2, ∑ b : SpinIndex, ∑ d : SpinIndex,
        ((1 / 4 : ℂ) * ((pairedAlgebraData.gamma i * pairedAlgebraData.gamma j) b d : ℂ)) •
          pairedAlgebraData.theta b B (pairedAlgebraData.theta d B v) := by
  have hcoeff (b d : SpinIndex) : ((pairedAlgebraData.sourceSpinPlaneGenerator i j b d / 2 : ℝ) : ℂ) =
      (1 / 4 : ℂ) * ((pairedAlgebraData.gamma i * pairedAlgebraData.gamma j) b d : ℂ) := by
    rw [sourceSpinPlaneGenerator, pairedAlgebraData.sourceGammaTwo_eq_mul i j hij]
    change (↑(((1 / 2 : ℝ) * (pairedAlgebraData.gamma i * pairedAlgebraData.gamma j) b d) / 2) : ℂ) = _
    push_cast
    ring
  let term (b d : SpinIndex) (B : ColorIndex 2) :=
    ((1 / 4 : ℂ) * ((pairedAlgebraData.gamma i * pairedAlgebraData.gamma j) b d : ℂ)) •
      pairedAlgebraData.theta b B (pairedAlgebraData.theta d B v)
  calc
    _ = ∑ b : SpinIndex, ∑ d : SpinIndex, ∑ B : ColorIndex 2, term b d B := by
      simp only [originalColorQuadratic, _root_.sum_apply, _root_.smul_apply,
        Finset.smul_sum, mul_apply_eq_comp, Matrix.of_apply, hcoeff, term,
        pairedAlgebraData_theta]
    _ = ∑ b : SpinIndex, ∑ B : ColorIndex 2, ∑ d : SpinIndex, term b d B := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

attribute [local irreducible] originalColorQuadratic

private theorem sum_spinColumns {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (A : Matrix SpinIndex SpinIndex ℂ) (v : SpinIndex → V) (w : SpinIndex → ℂ) :
    (∑ a : SpinIndex, w a • (∑ b : SpinIndex, A b a • v b)) =
      ∑ b : SpinIndex, (A *ᵥ w) b • v b := by
  calc
    _ = ∑ a : SpinIndex, ∑ b : SpinIndex, (A b a * w a) • v b := by
      simp only [Finset.smul_sum, smul_smul, mul_comm]
    _ = ∑ b : SpinIndex, ∑ a : SpinIndex, (A b a * w a) • v b := Finset.sum_comm
    _ = _ := by simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]

private theorem planeAt_highest (η : SpinIndex → SmoothCore 2) (hc : PairedSmoothColumnIntertwines η)
    (t : Fin 4) (X : Boson 2) :
    planeAt (planeLeft t) (planeRight t) X (∑ a : SpinIndex, fourPlaneHighestSpinor a • η a) =
      ((1 / 2 : ℂ) * Complex.I) • (∑ a : SpinIndex, fourPlaneHighestSpinor a • η a) X := by
  have hi : planeLeft t ≠ 8 := by
    intro h
    have h' : 2 * t.val = 8 := congrArg Fin.val h
    omega
  have hj : planeRight t ≠ 8 := by
    intro h
    have h' : 2 * t.val + 1 = 8 := congrArg Fin.val h
    omega
  have hij : planeLeft t ≠ planeRight t := by
    intro h
    have h' : 2 * t.val = 2 * t.val + 1 := congrArg Fin.val h
    omega
  let A := (pairedAlgebraData.sourceSpinPlaneGenerator (planeLeft t) (planeRight t)).map Complex.ofReal
  let L := planeAt (planeLeft t) (planeRight t) X
  have hAt (a : SpinIndex) : L (η a) = ∑ b : SpinIndex, A b a • η b X := by
    change planeAt (planeLeft t) (planeRight t) X (η a) = _
    rw [planeAt_apply, ← nonStarOrbitalDerivative_eq_coordinateSum (planeLeft t) (planeRight t) hij]
    simpa only [A, Matrix.map_apply, Complex.coe_smul] using
      pairedInfinitesimalNonStarColumn η hc (planeLeft t) (planeRight t) hi hj hij a X
  change L (∑ a : SpinIndex, fourPlaneHighestSpinor a • η a) = _
  calc
    _ = ∑ a : SpinIndex, fourPlaneHighestSpinor a • (∑ b : SpinIndex, A b a • η b X) := by
      simp only [map_sum, map_smul, hAt]
    _ = ∑ b : SpinIndex, (A *ᵥ fourPlaneHighestSpinor) b • η b X :=
      sum_spinColumns A (fun b => η b X) fourPlaneHighestSpinor
    _ = _ := by
      have he : A *ᵥ fourPlaneHighestSpinor = ((1 / 2 : ℂ) * Complex.I) • fourPlaneHighestSpinor :=
        pairedPlaneHighestSpinor_eigen t
      rw [he, coreCombination_apply]
      change (∑ b : SpinIndex, (((1 / 2 : ℂ) * Complex.I) * fourPlaneHighestSpinor b) • η b X) =
        ((1 / 2 : ℂ) * Complex.I) • ∑ a : SpinIndex, fourPlaneHighestSpinor a • η a X
      simp only [Finset.smul_sum, smul_smul]

private theorem originalFourPlaneGenerator_eq_sum (f : SmoothCore 2) (X : Boson 2) :
    originalFourPlaneGeneratorValue pairedAlgebraData f X =
      ∑ t : Fin 4, (-Complex.I) • planeAt (planeLeft t) (planeRight t) X f := by
  unfold originalFourPlaneGeneratorValue
  apply Finset.sum_congr rfl
  intro t _
  have hne : planeLeft t ≠ planeRight t := by
    intro h
    have h' : 2 * t.val = 2 * t.val + 1 := congrArg Fin.val h
    omega
  rw [planeAt_apply, sourceFock_apply (planeLeft t) (planeRight t) hne]
  exact congrArg (fun z : Fermion 2 => (-Complex.I) • z) (add_comm _ _)

attribute [local irreducible] originalFourPlaneGeneratorValue

private theorem sum_highestPlaneValues {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (p : Fin 4 → V) (z : V) (h : ∀ t, p t = ((1 / 2 : ℂ) * Complex.I) • z) :
    (∑ t : Fin 4, (-Complex.I) • p t) = (2 : ℂ) • z := by
  have hscalar : -Complex.I * ((1 / 2 : ℂ) * Complex.I) = (1 / 2 : ℂ) := by
    linear_combination -(1 / 2 : ℂ) * Complex.I_sq
  have hsum : (∑ _ : Fin 4, (1 / 2 : ℂ)) = 2 := by norm_num
  calc
    _ = ∑ _ : Fin 4, (1 / 2 : ℂ) • z := by
      apply Finset.sum_congr rfl
      intro t _
      rw [h t, smul_smul, hscalar]
    _ = _ := by rw [← Finset.sum_smul, hsum]

theorem pairedHighestSpinorCore_eigen (η : SpinIndex → SmoothCore 2)
    (hc : PairedSmoothColumnIntertwines η) (X : Boson 2) :
    originalFourPlaneGeneratorValue pairedAlgebraData
      (∑ a : SpinIndex, fourPlaneHighestSpinor a • η a) X =
      (2 : ℂ) • (∑ a : SpinIndex, fourPlaneHighestSpinor a • η a) X := by
  let f : SmoothCore 2 := ∑ a : SpinIndex, fourPlaneHighestSpinor a • η a
  have h := sum_highestPlaneValues (V := Fermion 2)
    (fun t => planeAt (planeLeft t) (planeRight t) X f) (f X) (fun t => planeAt_highest η hc t X)
  exact (originalFourPlaneGenerator_eq_sum f X).trans h

#print axioms pairedHighestSpinorCore_eigen
end
end FCP.BFSSP3AuxHardyG18HBD67B
