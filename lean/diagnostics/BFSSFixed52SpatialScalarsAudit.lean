import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SpatialScalars
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD33PairedRotationHaarProjection
import diagnostics.BFSSFixed52HilbertMassAudit

/-! Apply the scalar transport and row assembly directly to the paired compact rotation action. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A MeasureTheory
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped BigOperators Matrix.Norms.L2Operator

open private orbitalIsometry orbitalMatrix pairedRotationL2_ae from
  OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD32PairedRotationL2Action
open private pairedRotationHaarProjection_eq_of_mem_fixed from
  OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD33PairedRotationHaarProjection

attribute [local irreducible] pairedAlgebraData originalFixed52HilbertTrial
attribute [local instance] pairedRotationAmbient_topologicalGroup

private theorem spatial_unitary_orthogonal (a : unitary (Matrix SpaceIndex SpaceIndex ℝ)) :
    (a : Matrix SpaceIndex SpaceIndex ℝ) * (a : Matrix SpaceIndex SpaceIndex ℝ).transpose = 1 := by
  have h := Unitary.mul_star_self_of_mem a.property
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem spatialCoordinates_orbital (a : unitary (Matrix SpaceIndex SpaceIndex ℝ))
    (X : Boson 2) :
    SpatialCoordinates (a : Matrix SpaceIndex SpaceIndex ℝ) (trialCoordinates X)
      (trialCoordinates (orbitalIsometry a X)) := by
  intro k c
  let A : Matrix SpaceIndex SpaceIndex ℝ := a
  change Matrix.toEuclideanCLM (n := SpaceIndex × ColorIndex 2) (𝕜 := ℝ)
      (orbitalMatrix A) X (k, c) = ∑ l : SpaceIndex, A l k * X (l, c)
  have hlin := Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (orbitalMatrix A)
  calc
    _ = (orbitalMatrix A).toEuclideanLin X (k, c) :=
      congrArg (fun L : Boson 2 →ₗ[ℝ] Boson 2 => L X (k, c)) hlin
    _ = _ := by
      change (∑ p : SpaceIndex × ColorIndex 2, orbitalMatrix A (k, c) p * X p) = _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro l _
      simp only [orbitalMatrix, Matrix.blockDiagonal_apply, Matrix.transpose_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- All scalar factors in the literal row sum are fixed by the original orbital pullback. -/
theorem original_fixed52_spatial_scalars (g : PairedRotationGroup) (X : Boson 2) :
    let Y := orbitalIsometry (g : RotationAmbient).1 X
    invariantS (trialCoordinates Y) = invariantS (trialCoordinates X) ∧
    invariantU (trialCoordinates Y) = invariantU (trialCoordinates X) ∧
    ∀ w : ℚ × ℚ, gaussianProfile w Y = gaussianProfile w X := by
  have h := spatialCoordinates_orbital (g : RotationAmbient).1 X
  have ha := spatial_unitary_orthogonal (g : RotationAmbient).1
  exact ⟨(spatial_invariants ha h).1, (spatial_invariants ha h).2, spatial_gaussianProfile ha h⟩

/-- The remaining pointwise rotation condition on each frozen row at the generating planes. -/
def OriginalFixed52CoreRotationCovariant : Prop :=
  ∀ (i : RotationIndex) (t : ℝ) (X : Boson 2) (r : Row), r ∈ rows →
    let a := pairedRotationGenerator (i, t)
    (a.2.2 : Fermion 2 →L[ℂ] Fermion 2)
      (originalTrialCore pairedAlgebraData originalFixed52Seed r.family r.power
        (orbitalIsometry a.1 X)) =
    originalTrialCore pairedAlgebraData originalFixed52Seed r.family r.power X

private theorem lp_eq_of_pointwise_transport {B V : Type*} [MeasurableSpace B]
    [NormedAddCommGroup V] {μ : Measure B} {φ : B → B}
    (hφ : Measure.QuasiMeasurePreserving φ μ μ) (U : V → V)
    (f : B → V) (v w : Lp V 2 μ)
    (hv : (v : B → V) =ᵐ[μ] f)
    (hw : (w : B → V) =ᵐ[μ] fun x => U (v (φ x)))
    (hf : ∀ x, U (f (φ x)) = f x) : w = v := by
  apply Lp.ext
  have hp := hv.comp_tendsto hφ.tendsto_ae
  filter_upwards [hw, hp, hv] with x hrotate hpull hrep
  exact hrotate.trans ((congrArg U hpull).trans ((hf x).trans hrep.symm))

private theorem original_fixed52_ambient_rotation (a : RotationAmbient)
    (hcore : ∀ (X : Boson 2) (r : Row), r ∈ rows →
      (a.2.2 : Fermion 2 →L[ℂ] Fermion 2)
        (originalTrialCore pairedAlgebraData originalFixed52Seed r.family r.power
          (orbitalIsometry a.1 X)) =
      originalTrialCore pairedAlgebraData originalFixed52Seed r.family r.power X) :
    pairedRotationL2 a originalFixed52HilbertTrial = originalFixed52HilbertTrial := by
  let U := (a.2.2 : Fermion 2 →L[ℂ] Fermion 2)
  let f := originalGaussianTrial pairedAlgebraData originalFixed52Seed
  have ht (X : Boson 2) : U (f (orbitalIsometry a.1 X)) = f X :=
    originalGaussianTrial_spatial_transport pairedAlgebraData originalFixed52Seed
      (U.restrictScalars ℝ).toLinearMap (spatial_unitary_orthogonal a.1)
      (spatialCoordinates_orbital a.1 X) (hcore X)
  exact lp_eq_of_pointwise_transport
    (orbitalIsometry a.1).measurePreserving.quasiMeasurePreserving U f
    originalFixed52HilbertTrial (pairedRotationL2 a originalFixed52HilbertTrial)
    original_fixed52_hilbert_representative (pairedRotationL2_ae a originalFixed52HilbertTrial) ht

theorem original_fixed52_hilbert_rotation_of_core_covariance
    (hcore : OriginalFixed52CoreRotationCovariant) (g : PairedRotationGroup) :
    pairedRotationAction g originalFixed52HilbertTrial = originalFixed52HilbertTrial := by
  let ψ := originalFixed52HilbertTrial
  let fixes : Subgroup RotationAmbient :=
    { carrier := {a | pairedRotationL2 a ψ = ψ}
      one_mem' := pairedRotationL2_one ψ
      mul_mem' := by
        intro a b ha hb
        change pairedRotationL2 (a * b) ψ = ψ
        change pairedRotationL2 a ψ = ψ at ha
        change pairedRotationL2 b ψ = ψ at hb
        rw [pairedRotationL2_mul, hb, ha]
      inv_mem' := by
        intro a ha
        change pairedRotationL2 a ψ = ψ at ha
        change pairedRotationL2 a⁻¹ ψ = ψ
        calc
          _ = pairedRotationL2 a⁻¹ (pairedRotationL2 a ψ) := congrArg _ ha.symm
          _ = _ := by rw [← pairedRotationL2_mul, inv_mul_cancel, pairedRotationL2_one] }
  have hgen : Set.range pairedRotationGenerator ⊆ (fixes : Set RotationAmbient) := by
    rintro _ ⟨⟨i, t⟩, rfl⟩
    exact original_fixed52_ambient_rotation _ (hcore i t)
  have hclosed : IsClosed (fixes : Set RotationAmbient) :=
    isClosed_eq (pairedRotationL2_strongContinuous ψ) continuous_const
  have hsub : (Subgroup.closure (Set.range pairedRotationGenerator) : Set RotationAmbient) ⊆ fixes :=
    (Subgroup.closure_le (k := Set.range pairedRotationGenerator) (K := fixes)).mpr hgen
  have hg := g.property
  change (g : RotationAmbient) ∈
    ((Subgroup.closure (Set.range pairedRotationGenerator)).topologicalClosure : Set RotationAmbient) at hg
  rw [Subgroup.topologicalClosure_coe] at hg
  exact (closure_minimal hsub hclosed) hg

theorem normalized_fixed52_haar_of_core_covariance (hcore : OriginalFixed52CoreRotationCovariant) :
    pairedRotationHaarProjection normalizedFixed52HilbertTrial = normalizedFixed52HilbertTrial := by
  have hf : originalFixed52HilbertTrial ∈ pairedRotationFixedSpace :=
    original_fixed52_hilbert_rotation_of_core_covariance hcore
  have h := pairedRotationHaarProjection_eq_of_mem_fixed hf
  change (pairedRotationHaarProjection.restrictScalars ℝ)
      (‖originalFixed52HilbertTrial‖⁻¹ • originalFixed52HilbertTrial) = _
  rw [map_smul]
  change ‖originalFixed52HilbertTrial‖⁻¹ • pairedRotationHaarProjection originalFixed52HilbertTrial = _
  rw [h]
  rfl

#print axioms original_fixed52_spatial_scalars
#print axioms original_fixed52_hilbert_rotation_of_core_covariance
#print axioms normalized_fixed52_haar_of_core_covariance

end
end FCP.BFSSFixed52Independent
