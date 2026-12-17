import diagnostics.Fixed52ExchangeChunks.H3OrderedBinding
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52GaugeScalars

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52ActualCoreBinding
noncomputable section

open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSFixed52
open FCP.BFSSFixed52ColorSquareBinding FCP.BFSSFixed52H3OrderedBinding
open FCP.BFSSFixed52SeedKBinding FCP.BFSSFixed52Independent
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG3A FCP.BFSSSU2GaugeG4J
open scoped BigOperators Matrix

open private colorSquare phiNumerator in phiOperator
open private h3Contraction in h3Operator

section Functorial

variable {A B : Type*} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]

private theorem map_coreZ (C : A →ₐ[ℝ] B) (K : TrialColor → SpaceIndex → A)
    (x : TrialCoordinates) :
    C (coreZ K x) = coreZ (fun a i => C (K a i)) x := by
  simp only [coreZ, map_sum, map_smul]

private theorem map_colorEntry (C : A →ₐ[ℝ] B) (K : TrialColor → SpaceIndex → A)
    (x : TrialCoordinates) (a b : TrialColor) :
    C (colorEntry K x a b) = colorEntry (fun a i => C (K a i)) x a b := by
  simp only [colorEntry, map_sum, map_smul]

private theorem map_colorSquare (C : A →ₐ[ℝ] B) (K : TrialColor → SpaceIndex → A)
    (x : TrialCoordinates) :
    C (colorSquare K x) = colorSquare (fun a i => C (K a i)) x := by
  simp only [colorSquare, map_sum, map_pow, map_sub, map_colorEntry]

private theorem map_h3Operator (C : A →ₐ[ℝ] B) (K : TrialColor → SpaceIndex → A)
    (x : TrialCoordinates) :
    C (h3Operator K x) = h3Operator (fun a i => C (K a i)) x := by
  simp only [h3Operator, h3Contraction, map_sum, map_smul, map_mul]

theorem familyOperator_map (C : A →ₐ[ℝ] B) (K : TrialColor → SpaceIndex → A)
    (x : TrialCoordinates) (f : Family) (p : ℕ) :
    C (familyOperator K f p x) = familyOperator (fun a i => C (K a i)) f p x := by
  cases f <;> simp only [familyOperator, map_mul, map_pow, map_one, coreY, map_smul,
    map_coreZ, phiOperator, phiNumerator, map_sub, map_colorSquare, map_h3Operator]

end Functorial

section Coordinates

theorem scalar_invariants_of_color_rotation (R : ColorMatrixR) (hc : ColumnOrthogonal R)
    {x y : TrialCoordinates} (hxy : RotatedCoordinates R x y) :
    invariantS y = invariantS x ∧ invariantU y = invariantU x := by
  have hr : RowOrthogonal (fun a b => R b a) := hc
  have hg : rowGramMatrix y = rowGramMatrix x := by
    ext i j
    rw [rowGramMatrix_apply, rowGramMatrix_apply]
    have h (k : SpaceIndex) (a : Col) : y k a =
        mix (fun b d => R d b) (x k) a := by
      change y k a = ∑ b : Col, R a b • x k b
      exact hxy k a
    simp only [h]
    exact mixed_pair_sum (A := ℝ) (fun a b => R b a) hr (x i) (x j)
  exact scalar_invariants_of_rowGram_eq hg

def actualColor (g : GaugeGroup 2) : ColorMatrixR :=
  FCP.BFSSHPCARTL0B3AR3.sourceRealCoeff g

theorem actualColor_column (g : GaugeGroup 2) : ColumnOrthogonal (actualColor g) :=
  adjointCoefficient_orthogonal g

theorem actualColor_row (g : GaugeGroup 2) : RowOrthogonal (actualColor g) := by
  let R : Matrix Col Col ℝ := adjointColorMatrix g
  let S : Matrix Col Col ℝ := adjointColorMatrix g⁻¹
  have hc : R.transpose * R = 1 := adjointColorMatrix_orthogonal g
  have hi : R * S = 1 := by
    change adjointColorMatrix g * adjointColorMatrix g⁻¹ = 1
    rw [← adjointColorMatrix_mul, mul_inv_cancel, adjointColorMatrix_one]
  have ht : R.transpose = S := by
    calc
      _ = R.transpose * (R * S) := by rw [hi, mul_one]
      _ = S := by rw [← mul_assoc, hc, one_mul]
  have hrow : R * R.transpose = 1 := by rw [ht, hi]
  intro a b
  have h := congrArg (fun M : Matrix Col Col ℝ => M a b) hrow
  change (∑ d : Col, R a d * R b d) = if a = b then 1 else 0
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

theorem actualColor_coordinates (g : GaugeGroup 2) (X : Boson 2) :
    RotatedCoordinates (actualColor g) (trialCoordinates X)
      (trialCoordinates (pairedGaugeData.boson g X)) := by
  intro i a
  have h := congrArg (fun v : ColorVector 2 => v a)
    (pairedGaugeData.spatialColor_boson g X i)
  change spatialColor (pairedGaugeData.boson g X) i a =
    pairedAlgebraData.colorConjugate (g : ColorMatrix 2) (spatialColor X i) a at h
  rw [pairedAlgebraData.colorConjugate_coefficient] at h
  exact h

theorem actualColor_scalar_invariants (g : GaugeGroup 2) (X : Boson 2) :
    invariantS (trialCoordinates (pairedGaugeData.boson g X)) = invariantS (trialCoordinates X) ∧
    invariantU (trialCoordinates (pairedGaugeData.boson g X)) = invariantU (trialCoordinates X) :=
  scalar_invariants_of_color_rotation (actualColor g) (actualColor_column g)
    (actualColor_coordinates g X)

end Coordinates

abbrev Op := Fermion 2 →L[ℝ] Fermion 2

private def transportHom (U V : Op) (huv : U * V = 1) (hvu : V * U = 1) :
    Op →ₐ[ℝ] Op where
  toFun T := U * T * V
  map_one' := by rw [mul_one, huv]
  map_zero' := by simp
  map_add' A B := by rw [mul_add, add_mul]
  map_mul' A B := by
    symm
    calc
      _ = U * A * (V * U) * B * V := by
        simp only [mul_assoc]
      _ = _ := by
        rw [hvu, mul_one, mul_assoc U A B]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, mul_one, huv]

private theorem transportHom_eval (U V : Op) (huv : U * V = 1) (hvu : V * U = 1)
    (T : Op) (v : Fermion 2) :
    transportHom U V huv hvu T (U v) = U (T v) := by
  have h : V (U v) = v := by
    have he := congrArg (fun L : Op => L v) hvu
    exact he
  change (U * T * V) (U v) = _
  simp only [mul_apply_eq_comp, h]

theorem family_forward (U V : Op) (huv : U * V = 1) (hvu : V * U = 1)
    (R : ColorMatrixR) (hc : ColumnOrthogonal R) (hr : RowOrthogonal R)
    (K : TrialColor → SpaceIndex → Op) {x y : TrialCoordinates}
    (hxy : RotatedCoordinates R x y) (hs : invariantS x = invariantS y)
    (hK : ∀ a i v, U (K a i v) = mixedK R K a i (U v))
    (f : Family) (p : ℕ) (v : Fermion 2) :
    U (familyOperator K f p x v) = familyOperator K f p y (U v) := by
  let C := transportHom U V huv hvu
  have hKmap : (fun a i => C (K a i)) = mixedK R K := by
    funext a i
    apply ContinuousLinearMap.ext
    intro w
    have hw : U (V w) = w := congrArg (fun L : Op => L w) huv
    have he := transportHom_eval U V huv hvu (K a i) (V w)
    change C (K a i) (U (V w)) = U (K a i (V w)) at he
    rw [hw, hK a i (V w), hw] at he
    exact he
  have hf : C (familyOperator K f p x) = familyOperator K f p y := by
    rw [familyOperator_map, hKmap, allFamilies_mixedK R hc hr K hxy hs f p]
  have he := transportHom_eval U V huv hvu (familyOperator K f p x) v
  change C (familyOperator K f p x) (U v) = _ at he
  rw [hf] at he
  exact he.symm

private def fiberMap (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2) : Op :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

private theorem fiberMap_right (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2) :
    fiberMap U * fiberMap U.symm = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change U (U.symm v) = v
  exact U.apply_symm_apply v

private theorem fiberMap_left (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2) :
    fiberMap U.symm * fiberMap U = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change U.symm (U v) = v
  exact U.symm_apply_apply v

attribute [local irreducible] pairedAlgebraData

def originalRealK (a : TrialColor) (i : SpaceIndex) : Op :=
  (originalTrialK pairedAlgebraData a i).restrictScalars ℝ

theorem originalRealK_forward (g : GaugeGroup 2) (a : Col) (i : SpaceIndex) (v : Fermion 2) :
    fiberMap (pairedGaugeData.fermion g) (originalRealK a i v) =
      mixedK (actualColor g) originalRealK a i (fiberMap (pairedGaugeData.fermion g) v) := by
  simp only [mixedK, mix, sum_apply, smul_apply]
  change pairedGaugeData.fermion g (originalTrialK pairedAlgebraData a i v) =
    ∑ b : Col, FCP.BFSSHPCARTL0B3AR3.sourceRealCoeff g b a •
      originalTrialK pairedAlgebraData b i (pairedGaugeData.fermion g v)
  simpa only [FCP.BFSSHPCARTL0B3BR2.colorCoeff, Complex.coe_smul] using
    originalTrialK_actualGauge_forward g a i v

attribute [local irreducible] originalRealK

theorem originalCore_actualGauge_forward (g : GaugeGroup 2) (f : Family) (p : ℕ)
    (X : Boson 2) (v : Fermion 2) :
    pairedGaugeData.fermion g (originalTrialCore pairedAlgebraData v f p X) =
      originalTrialCore pairedAlgebraData (pairedGaugeData.fermion g v) f p
        (pairedGaugeData.boson g X) := by
  let U := pairedGaugeData.fermion g
  have h := family_forward (fiberMap U) (fiberMap U.symm)
    (fiberMap_right U) (fiberMap_left U) (actualColor g)
    (actualColor_column g) (actualColor_row g) originalRealK
    (actualColor_coordinates g X) (actualColor_scalar_invariants g X).1.symm
    (originalRealK_forward g) f p v
  unfold originalTrialCore
  unfold originalRealK at h
  exact h

theorem originalSeedCore_actualGauge_forward (g : GaugeGroup 2) (f : Family) (p : ℕ)
    (X : Boson 2) :
    pairedGaugeData.fermion g (originalTrialCore pairedAlgebraData originalFixed52Seed f p X) =
      originalTrialCore pairedAlgebraData originalFixed52Seed f p (pairedGaugeData.boson g X) := by
  rw [originalCore_actualGauge_forward, originalSeed_actualGauge_fixed]

#print axioms familyOperator_map
#print axioms scalar_invariants_of_color_rotation
#print axioms actualColor_column
#print axioms actualColor_row
#print axioms actualColor_coordinates
#print axioms actualColor_scalar_invariants
#print axioms family_forward
#print axioms originalRealK_forward
#print axioms originalCore_actualGauge_forward
#print axioms originalSeedCore_actualGauge_forward

end
end FCP.BFSSFixed52ActualCoreBinding
