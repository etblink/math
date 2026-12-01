import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD32PairedRotationL2Action
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Haar projection for the original paired spatial and Fock rotation action. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD33
noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxHardyG18HBD30 FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32
open scoped Matrix.Norms.L2Operator

abbrev PairedRotationGroup := ↥pairedCompactRotationGroup

attribute [local instance] pairedRotationAmbient_topologicalGroup pairedCompactRotationGroup_compact

instance pairedRotationGroup_measurableSpace : MeasurableSpace PairedRotationGroup :=
  borel PairedRotationGroup

instance pairedRotationGroup_borelSpace : BorelSpace PairedRotationGroup := ⟨rfl⟩

/-- Left Haar measure normalized on the entire compact group of paired rotations. -/
def pairedRotationHaar : Measure PairedRotationGroup :=
  haarMeasure (⊤ : PositiveCompacts PairedRotationGroup)

instance pairedRotationHaar_isHaar : IsHaarMeasure pairedRotationHaar :=
  isHaarMeasure_haarMeasure _

instance pairedRotationHaar_isProbability : IsProbabilityMeasure pairedRotationHaar where
  measure_univ := by
    simpa [pairedRotationHaar] using (haarMeasure_self (K₀ := (⊤ : PositiveCompacts PairedRotationGroup)))

/-- Restrict the qualified ambient action to the compact rotation group. -/
def pairedRotationAction (g : PairedRotationGroup) : FullL2 2 →L[ℂ] FullL2 2 :=
  pairedRotationL2 (g : RotationAmbient)

private theorem pairedRotationAction_continuous (v : FullL2 2) :
    Continuous (fun g => pairedRotationAction g v) :=
  (pairedRotationL2_strongContinuous v).comp continuous_subtype_val

private theorem pairedRotationOrbit_integrable (v : FullL2 2) :
    Integrable (fun g => pairedRotationAction g v) pairedRotationHaar :=
  (pairedRotationAction_continuous v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def pairedRotationAverage (v : FullL2 2) : FullL2 2 :=
  ∫ g, pairedRotationAction g v ∂pairedRotationHaar

private theorem pairedRotationAverage_norm_le (v : FullL2 2) :
    ‖pairedRotationAverage v‖ ≤ ‖v‖ := by
  calc
    ‖pairedRotationAverage v‖ ≤ ∫ g, ‖pairedRotationAction g v‖ ∂pairedRotationHaar :=
      norm_integral_le_integral_norm _
    _ = ‖v‖ := by simp [pairedRotationAction, pairedRotationL2_norm]

/-- The original rotation orbit integral as a bounded complex-linear operator. -/
def pairedRotationHaarProjection : FullL2 2 →L[ℂ] FullL2 2 := by
  let A : FullL2 2 →ₗ[ℂ] FullL2 2 :=
    { toFun := pairedRotationAverage
      map_add' := fun v w => by
        unfold pairedRotationAverage
        simp only [map_add]
        exact integral_add (pairedRotationOrbit_integrable v) (pairedRotationOrbit_integrable w)
      map_smul' := fun c v => by
        unfold pairedRotationAverage
        simp only [map_smul]
        exact integral_smul c _ }
  exact A.mkContinuous 1 fun v => by
    change ‖pairedRotationAverage v‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using pairedRotationAverage_norm_le v

theorem pairedRotationHaarProjection_apply (v : FullL2 2) :
    pairedRotationHaarProjection v = ∫ g, pairedRotationAction g v ∂pairedRotationHaar :=
  rfl

theorem pairedRotationHaarProjection_norm_le_one : ‖pairedRotationHaarProjection‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  change ‖pairedRotationAverage v‖ ≤ 1 * ‖v‖
  simpa only [one_mul] using pairedRotationAverage_norm_le v

/-- Vectors fixed by every paired rotation of the original Hilbert space. -/
def pairedRotationFixedSpace : Submodule ℂ (FullL2 2) where
  carrier := {v | ∀ g, pairedRotationAction g v = v}
  zero_mem' := fun g => map_zero (pairedRotationAction g)
  add_mem' := by
    intro v w hv hw g
    rw [map_add, hv g, hw g]
  smul_mem' := by
    intro c v hv g
    rw [map_smul, hv g]

theorem pairedRotationHaarProjection_mem_fixed (v : FullL2 2) :
    pairedRotationHaarProjection v ∈ pairedRotationFixedSpace := by
  change ∀ h, pairedRotationAction h (pairedRotationHaarProjection v) = pairedRotationHaarProjection v
  intro h
  rw [pairedRotationHaarProjection_apply]
  calc
    _ = ∫ g, pairedRotationAction h (pairedRotationAction g v) ∂pairedRotationHaar :=
      ((pairedRotationAction h).integral_comp_comm (pairedRotationOrbit_integrable v)).symm
    _ = ∫ g, pairedRotationAction (h * g) v ∂pairedRotationHaar := by
      apply integral_congr_ae
      filter_upwards with g
      exact (pairedRotationL2_mul (h : RotationAmbient) (g : RotationAmbient) v).symm
    _ = _ := integral_mul_left_eq_self (fun g => pairedRotationAction g v) h

private theorem pairedRotationHaarProjection_eq_of_mem_fixed {v : FullL2 2}
    (hv : v ∈ pairedRotationFixedSpace) : pairedRotationHaarProjection v = v := by
  have h : ∀ g, pairedRotationAction g v = v := hv
  simp [pairedRotationHaarProjection_apply, h]

theorem pairedRotationHaarProjection_idempotent (v : FullL2 2) :
    pairedRotationHaarProjection (pairedRotationHaarProjection v) = pairedRotationHaarProjection v :=
  pairedRotationHaarProjection_eq_of_mem_fixed (pairedRotationHaarProjection_mem_fixed v)

theorem pairedRotationHaarProjection_range_eq_fixed :
    LinearMap.range pairedRotationHaarProjection.toLinearMap = pairedRotationFixedSpace := by
  apply le_antisymm
  · rintro w ⟨v, rfl⟩
    exact pairedRotationHaarProjection_mem_fixed v
  · intro v hv
    exact ⟨v, pairedRotationHaarProjection_eq_of_mem_fixed hv⟩

/-- The difference between a vector and its average is orthogonal to every fixed vector. -/
theorem pairedRotationHaarProjection_residual_orthogonal (v w : FullL2 2)
    (hw : w ∈ pairedRotationFixedSpace) :
    inner ℂ (v - pairedRotationHaarProjection v) w = 0 := by
  have hfixed : ∀ g, pairedRotationAction g w = w := hw
  have hinner (g : PairedRotationGroup) : inner ℂ w (pairedRotationAction g v) = inner ℂ w v := by
    let U : FullL2 2 →ₗᵢ[ℂ] FullL2 2 :=
      { toLinearMap := (pairedRotationAction g).toLinearMap
        norm_map' := pairedRotationL2_norm (g : RotationAmbient) }
    have h : inner ℂ (pairedRotationAction g w) (pairedRotationAction g v) = inner ℂ w v :=
      U.inner_map_map w v
    rw [hfixed g] at h
    exact h
  have haverage : inner ℂ w (pairedRotationHaarProjection v) = inner ℂ w v := by
    rw [pairedRotationHaarProjection_apply]
    calc
      _ = ∫ g, inner ℂ w (pairedRotationAction g v) ∂pairedRotationHaar :=
        ((innerSL ℂ w).integral_comp_comm (pairedRotationOrbit_integrable v)).symm
      _ = _ := by simp [hinner]
  rw [inner_eq_zero_symm, inner_sub_right, haverage, sub_self]

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

/-- Normalized Haar averaging carries each original Hamiltonian graph point to another. -/
theorem pairedRotationHaarProjection_physicalHamiltonian (u : (H₀).domain) :
    ∃ v : (H₀).domain,
      (((v : P₀) : FullL2 2), ((H₀ v : P₀) : FullL2 2)) =
        (pairedRotationHaarProjection ((u : P₀) : FullL2 2),
          pairedRotationHaarProjection ((H₀ u : P₀) : FullL2 2)) := by
  simp only [pairedRotationHaarProjection_apply]
  exact pairedHamiltonian_average_of_word_limits pairedRotationHaar
    (fun g v => pairedRotationAction g v) u
    (pairedRotationAction_continuous _) (pairedRotationAction_continuous _)
    (fun g => pairedRotationL2_orbit_mem_wordClosure g _ _)

/-- The projection also preserves the whole original physical Hilbert space. -/
theorem pairedRotationHaarProjection_mem_physical (v : P₀) :
    pairedRotationHaarProjection (v : FullL2 2) ∈ P₀ := by
  let S : Set P₀ := (fun x : P₀ => pairedRotationHaarProjection (x : FullL2 2)) ⁻¹' (P₀ : Set (FullL2 2))
  have hclosed : IsClosed S :=
    pairedGaugeData.physicalSpace_closed.preimage
      (pairedRotationHaarProjection.continuous.comp continuous_subtype_val)
  have hsub : ((H₀).domain : Set P₀) ⊆ S := by
    intro u hu
    obtain ⟨w, hw⟩ := pairedRotationHaarProjection_physicalHamiltonian ⟨u, hu⟩
    have h : ((w : P₀) : FullL2 2) = pairedRotationHaarProjection (u : FullL2 2) :=
      congrArg Prod.fst hw
    change pairedRotationHaarProjection (u : FullL2 2) ∈ P₀
    rw [← h]
    exact (w : P₀).property
  have hv : v ∈ closure ((H₀).domain : Set P₀) := by
    rw [(originalMinimalPhysicalNormalizedHamiltonian_domain_dense pairedAlgebraData pairedGaugeData).closure_eq]
    exact Set.mem_univ v
  exact (closure_minimal hsub hclosed) hv

#print axioms pairedRotationHaarProjection_apply
#print axioms pairedRotationHaarProjection_norm_le_one
#print axioms pairedRotationHaarProjection_idempotent
#print axioms pairedRotationHaarProjection_range_eq_fixed
#print axioms pairedRotationHaarProjection_residual_orthogonal
#print axioms pairedRotationHaarProjection_physicalHamiltonian
#print axioms pairedRotationHaarProjection_mem_physical
end
end FCP.BFSSP3AuxHardyG18HBD33
