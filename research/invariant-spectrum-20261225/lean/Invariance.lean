import Trial
import Approximation
import diagnostics.BFSSFixed52SpatialScalarsAudit

/-! LOCAL CANDIDATE, not qualified. Obligation S10: the trial functions for the original field are gauge equivariant and rotation covariant, and a function with the second property is fixed by the rotation average.

The step from generators to the average repeats, for any vector, the argument of `original_fixed52_hilbert_rotation_of_core_covariance` (run 48683264259). -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.Invariance
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18G MeasureTheory Polynomial
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33
open scoped Matrix.Norms.L2Operator
open private orbitalIsometry orbitalIsometry_plane pairedRotationL2_ae from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD32PairedRotationL2Action
attribute [local instance] pairedRotationAmbient_topologicalGroup

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed

/-! ### From generators to the average. -/

/-- A vector fixed by the generating rotations is fixed by the average. -/
theorem average_of_generators {ψ : FullL2 2} (h : ∀ a, pairedRotationL2 (pairedRotationGenerator a) ψ = ψ) : pairedRotationHaarProjection ψ = ψ := by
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
    rintro _ ⟨a, rfl⟩; exact h a
  have hclosed : IsClosed (fixes : Set RotationAmbient) := isClosed_eq (pairedRotationL2_strongContinuous ψ) continuous_const
  have hsub : (Subgroup.closure (Set.range pairedRotationGenerator) : Set RotationAmbient) ⊆ fixes :=
    (Subgroup.closure_le (k := Set.range pairedRotationGenerator) (K := fixes)).mpr hgen
  have hfix : ψ ∈ pairedRotationFixedSpace := by
    change ∀ g, pairedRotationAction g ψ = ψ
    intro g
    have hg := g.property
    change (g : RotationAmbient) ∈ ((Subgroup.closure (Set.range pairedRotationGenerator)).topologicalClosure : Set RotationAmbient) at hg
    rw [Subgroup.topologicalClosure_coe] at hg
    exact (closure_minimal hsub hclosed) hg
  rw [← pairedRotationHaarProjection_range_eq_fixed] at hfix
  obtain ⟨v, hv⟩ := hfix
  have hv' : pairedRotationHaarProjection v = ψ := hv
  rw [← hv', pairedRotationHaarProjection_idempotent]

theorem lp_transport {B V : Type*} [MeasurableSpace B] [NormedAddCommGroup V] {ν : Measure B} {φ : B → B} (hφ : Measure.QuasiMeasurePreserving φ ν ν) (U : V → V) (f : B → V) (v w : Lp V 2 ν)
    (hv : (v : B → V) =ᵐ[ν] f) (hw : (w : B → V) =ᵐ[ν] fun x => U (v (φ x))) (hf : ∀ x, U (f (φ x)) = f x) : w = v := by
  apply Lp.ext
  have hp := hv.comp_tendsto hφ.tendsto_ae
  filter_upwards [hw, hp, hv] with x hrotate hpull hrep
  exact hrotate.trans ((congrArg U hpull).trans ((hf x).trans hrep.symm))

theorem core_ae (φ : SmoothCore 2) : ((coreToL2 φ : FullL2 2) : Boson 2 → Fermion 2) =ᵐ[volume] φ := coreToL2_ae φ

theorem ambient_fixed (a : RotationAmbient) {φ : SmoothCore 2} (h : ∀ x, (a.2.2 : Fermion 2 →L[ℂ] Fermion 2) (φ (orbitalIsometry a.1 x)) = φ x) : pairedRotationL2 a (coreToL2 φ) = coreToL2 φ :=
  lp_transport (orbitalIsometry a.1).measurePreserving.quasiMeasurePreserving (a.2.2 : Fermion 2 →L[ℂ] Fermion 2) φ (coreToL2 φ) (pairedRotationL2 a (coreToL2 φ)) (core_ae φ) (pairedRotationL2_ae a (coreToL2 φ)) h

theorem generator_fermion (i : RotationIndex) (t : ℝ) : (pairedRotationGenerator (i, t)).2.2 = planeUnitary M i.val t := by
  unfold pairedRotationGenerator; rfl

/-- **Pointwise covariance in the generating planes gives a fixed vector.** -/
theorem average_core_of_planes {φ : SmoothCore 2} (h : ∀ (i : SpaceIndex), i ≠ 8 → ∀ (t : ℝ) (x : Boson 2), (planeUnitary M i t : Fermion 2 →L[ℂ] Fermion 2) (φ (orbitalPlaneIsometry i t x)) = φ x) :
    pairedRotationHaarProjection (coreToL2 φ) = coreToL2 φ := by
  refine average_of_generators fun ⟨i, t⟩ => ambient_fixed _ fun x => ?_
  rw [generator_fermion, orbitalIsometry_plane i t x]
  exact h i.val i.property t x

/-! ### The trial functions for the original field. -/

set_option linter.defProp false in
/-- **The original field and the invariant vector have all properties used in the estimate.** -/
def original_data := Trial.Data.of_pack FieldBound.pack

/-- The trial function in the original model. -/
def Ψ (k L : ℝ) : Boson 2 → Fermion 2 := Trial.Φ FieldPowers.Y s₀ k L

theorem V_invariant (x : Boson 2) : PotentialCalc.V x = invariantU (trialCoordinates x) := by
  have h : ∀ f : Fin 3 → Fin 3 → ℝ, ∑ a : Fin 3, ∑ b ∈ Finset.Ioi a, f a b = f 0 1 + f 0 2 + f 1 2 := fun f => by
    rw [Fin.sum_univ_three, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide, show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide]
    rw [Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty, add_zero]
  exact (h fun a b => PotentialCalc.M a a x * PotentialCalc.M b b x - PotentialCalc.M a b x ^ 2).symm

/-- **Gauge equivariance.** -/
theorem Ψ_gauge (k L : ℝ) (g : GaugeGroup 2) (x : Boson 2) : Ψ k L ((G).boson g x) = (G).fermion g (Ψ k L x) :=
  (original_data.transport k L (R := (G).boson g) (U := (G).fermion g) (fun x => ((G).boson g).norm_map x) (fun t x => map_smul _ t x)
    (fun x => by rw [V_invariant, V_invariant]; exact (FCP.BFSSFixed52ActualCoreBinding.actualColor_scalar_invariants g x).2) (fun c v => map_smul _ c v) (fun y => FieldPowers.Z_gauge AnchorLevels.P g y) x).symm

/-- **Rotation covariance** in the planes `(i, 8)`. -/
theorem Ψ_plane (k L : ℝ) (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) : (planeUnitary M i t : Fermion 2 →L[ℂ] Fermion 2) (Ψ k L (orbitalPlaneIsometry i t x)) = Ψ k L x := by
  have hV : ∀ x, PotentialCalc.V (orbitalPlaneIsometry i t x) = PotentialCalc.V x := fun x => by
    rw [V_invariant, V_invariant]
    exact (spatial_invariants (FCP.BFSSP3AuxHardyG18HBD7.realSpatialPlaneRotation_orthogonal i t).2 (fun j a => orbitalPlaneIsometry_apply i t x j a)).2
  let R := (orbitalPlaneIsometry i t).symm
  have h := original_data.transport k L (R := R) (U := (planeUnitary M i t : Fermion 2 →L[ℂ] Fermion 2)) (fun x => R.norm_map x) (fun t x => map_smul _ t x)
    (fun x => by rw [← hV (R x)]; exact congrArg PotentialCalc.V ((orbitalPlaneIsometry i t).apply_symm_apply x)) (fun c v => map_smul _ c v)
    (fun y => by
      have h1 := FieldPowers.Z_plane AnchorLevels.P i hi t (R y)
      rw [show orbitalPlaneIsometry i t (R y) = y from (orbitalPlaneIsometry i t).apply_symm_apply y] at h1
      exact h1) (orbitalPlaneIsometry i t x)
  rw [show R (orbitalPlaneIsometry i t x) = x from (orbitalPlaneIsometry i t).symm_apply_apply x] at h
  exact h

#print axioms average_core_of_planes
#print axioms original_data
#print axioms Ψ_gauge
#print axioms Ψ_plane
end
end FCP.Invariance
