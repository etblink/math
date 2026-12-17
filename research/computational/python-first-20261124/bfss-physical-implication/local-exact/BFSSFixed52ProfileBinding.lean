import diagnostics.Fixed52ExchangeChunks.ActualCoreBinding
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52GaussianProfile

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52ProfileBinding
noncomputable section

open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSFixed52
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSFixed52ActualCoreBinding
open MeasureTheory Metric Set
open scoped BigOperators Pointwise

open private sphereArea in profileSphereMeasure
open private projectionSq in profileQuadratic

/-- Restrict a genuine linear isometry to the literal unit sphere. -/
def sphereMap (e : ProfileAxis ≃ₗᵢ[ℝ] ProfileAxis) (n : ProfileSphere) : ProfileSphere :=
  ⟨e n.val, mem_sphere_zero_iff_norm.mpr
    ((e.norm_map n.val).trans (mem_sphere_zero_iff_norm.mp n.property))⟩

def sphereHomeomorph (e : ProfileAxis ≃ₗᵢ[ℝ] ProfileAxis) :
    ProfileSphere ≃ₜ ProfileSphere where
  toFun := sphereMap e
  invFun := sphereMap e.symm
  left_inv n := by
    apply Subtype.ext
    exact e.symm_apply_apply n.val
  right_inv n := by
    apply Subtype.ext
    exact e.apply_symm_apply n.val
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

def sphereEquiv (e : ProfileAxis ≃ₗᵢ[ℝ] ProfileAxis) :
    ProfileSphere ≃ᵐ ProfileSphere := (sphereHomeomorph e).toMeasurableEquiv

private def radialCone (s : Set ProfileSphere) : Set ProfileAxis :=
  Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)

theorem radialCone_preimage (e : ProfileAxis ≃ₗᵢ[ℝ] ProfileAxis)
    (s : Set ProfileSphere) :
    radialCone (sphereEquiv e ⁻¹' s) = e ⁻¹' radialCone s := by
  ext x
  constructor
  · rintro ⟨t, ht, v, ⟨n, hn, rfl⟩, hx⟩
    change e x ∈ radialCone s
    refine ⟨t, ht, e n.val, ⟨sphereEquiv e n, hn, rfl⟩, ?_⟩
    rw [← hx, map_smul]
  · intro hx
    change e x ∈ radialCone s at hx
    obtain ⟨t, ht, v, ⟨n, hn, rfl⟩, he⟩ := hx
    let m := (sphereEquiv e).symm n
    have hm : sphereEquiv e m = n := (sphereEquiv e).apply_symm_apply n
    have hmem : m ∈ sphereEquiv e ⁻¹' s := by
      change sphereEquiv e m ∈ s
      rw [hm]
      exact hn
    refine ⟨t, ht, m.val, ⟨m, hmem, rfl⟩, ?_⟩
    apply e.injective
    rw [map_smul]
    have hv : e m.val = n.val := congrArg Subtype.val hm
    rw [hv]
    exact he

theorem sphereArea_map (e : ProfileAxis ≃ₗᵢ[ℝ] ProfileAxis) :
    Measure.map (sphereEquiv e) sphereArea = sphereArea := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (sphereEquiv e).measurable hs]
  change (volume : Measure ProfileAxis).toSphere (sphereEquiv e ⁻¹' s) =
    (volume : Measure ProfileAxis).toSphere s
  rw [Measure.toSphere_apply' _ (hs.preimage (sphereEquiv e).measurable),
    Measure.toSphere_apply' _ hs]
  change (Module.finrank ℝ ProfileAxis : ENNReal) *
      (volume : Measure ProfileAxis) (radialCone (sphereEquiv e ⁻¹' s)) =
    (Module.finrank ℝ ProfileAxis : ENNReal) * (volume : Measure ProfileAxis) (radialCone s)
  rw [radialCone_preimage]
  have h := (e.toHomeomorph.toMeasurableEquiv).map_apply (μ := (volume : Measure ProfileAxis))
    (radialCone s)
  change (Measure.map e (volume : Measure ProfileAxis)) (radialCone s) =
    (volume : Measure ProfileAxis) (e ⁻¹' radialCone s) at h
  rw [e.measurePreserving.map_eq] at h
  rw [← h]

theorem profileSphere_preserving (e : ProfileAxis ≃ₗᵢ[ℝ] ProfileAxis) :
    MeasurePreserving (sphereEquiv e) profileSphereMeasure profileSphereMeasure := by
  refine ⟨(sphereEquiv e).measurable, ?_⟩
  unfold profileSphereMeasure
  rw [Measure.map_smul _ (sphereEquiv e).measurable.aemeasurable, sphereArea_map]

/-- The exact original adjoint action, now on the profile direction space. -/
def actualAxis (g : GaugeGroup 2) : ProfileAxis ≃ₗᵢ[ℝ] ProfileAxis where
  toLinearEquiv := {
    toFun := pairedAlgebraData.colorConjugate (g : ColorMatrix 2)
    invFun := pairedAlgebraData.colorConjugate ((g⁻¹ : GaugeGroup 2) : ColorMatrix 2)
    left_inv := by
      intro x
      calc
        _ = pairedAlgebraData.colorConjugate (((g⁻¹ * g : GaugeGroup 2) : ColorMatrix 2)) x :=
          (pairedAlgebraData.colorConjugate_mul _ _ g.prop.1 x).symm
        _ = x := by rw [inv_mul_cancel]; exact pairedAlgebraData.colorConjugate_one x
    right_inv := by
      intro x
      calc
        _ = pairedAlgebraData.colorConjugate (((g * g⁻¹ : GaugeGroup 2) : ColorMatrix 2)) x :=
          (pairedAlgebraData.colorConjugate_mul _ _ (g⁻¹).prop.1 x).symm
        _ = x := by rw [mul_inv_cancel]; exact pairedAlgebraData.colorConjugate_one x
    map_add' := by
      intro x y
      exact map_add (pairedAlgebraData.colorConjugate (g : ColorMatrix 2)) x y
    map_smul' := by
      intro t x
      exact map_smul (pairedAlgebraData.colorConjugate (g : ColorMatrix 2)) t x
  }
  norm_map' := by
    intro x
    have h := pairedAlgebraData.colorConjugate_inner (g : ColorMatrix 2) g.prop.1 x x
    have hs : ‖pairedAlgebraData.colorConjugate (g : ColorMatrix 2) x‖ ^ 2 = ‖x‖ ^ 2 := by
      calc
        _ = inner ℝ (pairedAlgebraData.colorConjugate (g : ColorMatrix 2) x)
              (pairedAlgebraData.colorConjugate (g : ColorMatrix 2) x) :=
          (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ x x := h
        _ = _ := real_inner_self_eq_norm_sq _
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem actualAxis_apply (g : GaugeGroup 2) (v : ProfileAxis) (a : TrialColor) :
    actualAxis g v a = ∑ b : TrialColor, actualColor g a b * v b :=
  pairedAlgebraData.colorConjugate_coefficient g v a

theorem projectionSq_actualGauge (g : GaugeGroup 2) (n : ProfileSphere) (X : Boson 2) :
    projectionSq (sphereEquiv (actualAxis g) n) (trialCoordinates (pairedGaugeData.boson g X)) =
      projectionSq n (trialCoordinates X) := by
  unfold projectionSq
  apply Finset.sum_congr rfl
  intro i _
  have h (a : TrialColor) :
      (sphereEquiv (actualAxis g) n).val a =
        FCP.BFSSFixed52ColorSquareBinding.mix (fun b d => actualColor g d b) (fun b => n.val b) a := by
    change actualAxis g n.val a = ∑ b : TrialColor, actualColor g a b • n.val b
    exact actualAxis_apply g n.val a
  have hx (a : TrialColor) :
      trialCoordinates (pairedGaugeData.boson g X) i a =
        FCP.BFSSFixed52ColorSquareBinding.mix (fun b d => actualColor g d b)
          (trialCoordinates X i) a := by
    change _ = ∑ b : TrialColor, actualColor g a b • trialCoordinates X i b
    exact actualColor_coordinates g X i a
  rw [show (∑ a : TrialColor, (sphereEquiv (actualAxis g) n).val a *
        trialCoordinates (pairedGaugeData.boson g X) i a) =
      ∑ a : TrialColor, n.val a * trialCoordinates X i a by
    simp only [h, hx]
    exact FCP.BFSSFixed52ColorSquareBinding.mixed_pair_sum (A := ℝ)
      (fun b d => actualColor g d b) (actualColor_column g)
      (fun b => n.val b) (trialCoordinates X i)]

theorem profileQuadratic_actualGauge (g : GaugeGroup 2) (n : ProfileSphere)
    (X : Boson 2) (w : ℚ × ℚ) :
    profileQuadratic w (sphereEquiv (actualAxis g) n) (trialCoordinates (pairedGaugeData.boson g X)) =
      profileQuadratic w n (trialCoordinates X) := by
  unfold profileQuadratic
  rw [(actualColor_scalar_invariants g X).1, projectionSq_actualGauge]

theorem gaussianProfile_actualGauge (g : GaugeGroup 2) (X : Boson 2) (w : ℚ × ℚ) :
    gaussianProfile w (pairedGaugeData.boson g X) = gaussianProfile w X := by
  let e := sphereEquiv (actualAxis g)
  let f := fun n : ProfileSphere =>
    Real.exp (-profileQuadratic w n (trialCoordinates (pairedGaugeData.boson g X)) / 2)
  have h := (profileSphere_preserving (actualAxis g)).integral_comp e.measurableEmbedding f
  change (∫ n, f (e n) ∂profileSphereMeasure) = (∫ n, f n ∂profileSphereMeasure) at h
  unfold gaussianProfile
  change (∫ n, f n ∂profileSphereMeasure) = _
  rw [← h]
  apply integral_congr_ae
  filter_upwards with n
  change Real.exp (-profileQuadratic w (sphereEquiv (actualAxis g) n)
    (trialCoordinates (pairedGaugeData.boson g X)) / 2) = _
  rw [profileQuadratic_actualGauge]

#print axioms radialCone_preimage
#print axioms sphereArea_map
#print axioms profileSphere_preserving
#print axioms actualAxis_apply
#print axioms projectionSq_actualGauge
#print axioms profileQuadratic_actualGauge
#print axioms gaussianProfile_actualGauge

end
end FCP.BFSSFixed52ProfileBinding
