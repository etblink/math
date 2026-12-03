import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD49PointwiseHaarAverage
import OAI.Analysis.VlasovMaxwell.Regularity.SmoothIntegral

/-! Smoothness of the original pointwise Haar average in the bosonic variable. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD51
noncomputable section
open MeasureTheory
open scoped ContDiff

open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD33
open FCP.BFSSP3AuxHardyG18HBD34 FCP.BFSSP3AuxHardyG18HBD48
open FCP.BFSSP3AuxHardyG18HBD49
open scoped BigOperators Matrix.Norms.L2Operator

attribute [local instance] pairedRotationAmbient_topologicalGroup pairedCompactRotationGroup_compact

private abbrev SpatialRotation := unitary (Matrix SpaceIndex SpaceIndex ℝ)
private abbrev BosonLabel := SpaceIndex × ColorIndex 2

private def orbitalOperator (g : PairedRotationGroup) : Boson 2 →L[ℝ] Boson 2 :=
  (pairedAmbientOrbitalIsometry (g : RotationAmbient).1).toContinuousLinearEquiv.toContinuousLinearMap

private theorem orbitalOperator_continuous : Continuous orbitalOperator := by
  let block (a : SpatialRotation) : Matrix BosonLabel BosonLabel ℝ :=
    Matrix.blockDiagonal (fun _ : ColorIndex 2 => (a : Matrix SpaceIndex SpaceIndex ℝ).transpose)
  have hblock : Continuous block := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun a : SpatialRotation =>
      if i.2 = j.2 then (a : Matrix SpaceIndex SpaceIndex ℝ) j.1 i.1 else 0)
    by_cases h : i.2 = j.2
    · simp only [ite_eq_left h]
      exact (continuous_apply i.1).comp ((continuous_apply j.1).comp continuous_subtype_val)
    · simp only [ite_eq_right h]
      exact continuous_const
  let matrixOperator := Matrix.toEuclideanCLM (n := BosonLabel) (𝕜 := ℝ)
  have hop : Continuous matrixOperator := matrixOperator.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hspatial : Continuous (fun g : PairedRotationGroup => (g : RotationAmbient).1) :=
    continuous_fst.comp continuous_subtype_val
  change Continuous (fun g : PairedRotationGroup => matrixOperator (block (g : RotationAmbient).1))
  exact hop.comp (hblock.comp hspatial)

private def fiberOperator (a b : SpinIndex) (g : PairedRotationGroup) : Fermion 2 →L[ℝ] Fermion 2 :=
  ((↑(pairedRotationSpinMatrix ((g⁻¹ : PairedRotationGroup) : RotationAmbient) b a) : ℂ) •
    ((g : RotationAmbient).2.2 : Fermion 2 →L[ℂ] Fermion 2)).restrictScalars ℝ

private theorem fiberOperator_continuous (a b : SpinIndex) : Continuous (fiberOperator a b) := by
  have hs : Continuous pairedRotationSpinMatrix :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hspin : Continuous (fun g : PairedRotationGroup => pairedRotationSpinMatrix (g : RotationAmbient)) :=
    hs.comp continuous_subtype_val
  have hentry : Continuous (fun g : PairedRotationGroup =>
      pairedRotationSpinMatrix ((g⁻¹ : PairedRotationGroup) : RotationAmbient) b a) :=
    (continuous_apply a).comp ((continuous_apply b).comp (hspin.comp continuous_inv))
  have hfock : Continuous (fun g : PairedRotationGroup =>
      ((g : RotationAmbient).2.2 : Fermion 2 →L[ℂ] Fermion 2)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  exact (ContinuousLinearMap.restrictScalarsL ℂ (Fermion 2) (Fermion 2) ℝ ℝ).continuous.comp
    ((Complex.continuous_ofReal.comp hentry).smul hfock)

private def orbitTerm (η : SpinIndex → SmoothCore 2) (a b : SpinIndex)
    (g : PairedRotationGroup) : Boson 2 → Fermion 2 :=
  fiberOperator a b g ∘ (η b : Boson 2 → Fermion 2) ∘ orbitalOperator g

private theorem orbit_eq_sum_terms (η : SpinIndex → SmoothCore 2) (a : SpinIndex)
    (g : PairedRotationGroup) (X : Boson 2) :
    pairedSmoothColumnOrbit η g a X = ∑ b : SpinIndex, orbitTerm η a b g X := by
  let ev : SmoothCore 2 →ₗ[ℂ] Fermion 2 :=
    { toFun := fun f => f X
      map_add' := fun f k => rfl
      map_smul' := fun c f => rfl }
  change ev (∑ b : SpinIndex,
    (↑(pairedRotationSpinMatrix ((g⁻¹ : PairedRotationGroup) : RotationAmbient) b a) : ℂ) •
      pairedAmbientCoreAction (g : RotationAmbient) (η b)) = _
  simp only [_root_.map_sum, map_smul]
  rfl


/-- The pointwise average of the original smooth orbit is smooth in the bosonic coordinate. -/
theorem pairedPointwiseColumnAverage_contDiff (η : SpinIndex → SmoothCore 2) (a : SpinIndex) :
    ContDiff ℝ ∞ (pairedPointwiseColumnAverage η a) := by
  let Parameters := (Boson 2 →L[ℝ] Boson 2) × (SpinIndex → (Fermion 2 →L[ℝ] Fermion 2))
  let parameters (g : PairedRotationGroup) : Parameters :=
    (orbitalOperator g, fun b => fiberOperator a b g)
  let evaluate (p : Parameters × Boson 2) : Fermion 2 :=
    ∑ b : SpinIndex, p.1.2 b (η b (p.1.1 p.2))
  have hparameters : Continuous parameters :=
    orbitalOperator_continuous.prodMk (continuous_pi (fiberOperator_continuous a))
  have hevaluate : ContDiff ℝ ∞ evaluate := by
    change ContDiff ℝ ∞ (fun p : Parameters × Boson 2 =>
      ∑ b : SpinIndex, p.1.2 b (η b (p.1.1 p.2)))
    apply ContDiff.sum
    intro b _
    have hR : ContDiff ℝ ∞ (fun p : Parameters × Boson 2 => p.1.1) :=
      contDiff_fst.comp contDiff_fst
    have hF : ContDiff ℝ ∞ (fun p : Parameters × Boson 2 => p.1.2 b) :=
      (contDiff_apply ℝ (Fermion 2 →L[ℝ] Fermion 2) b).comp (contDiff_snd.comp contDiff_fst)
    exact hF.clm_apply ((η b).contDiff.comp (hR.clm_apply contDiff_snd))
  have hfamily : OAI.RVM.SmoothCompactFamily
      (fun (g : PairedRotationGroup) X => pairedSmoothColumnOrbit η g a X) := by
    have h := OAI.RVM.SmoothCompactFamily.ofJoint hevaluate hparameters
    have heq : (fun (g : PairedRotationGroup) X => pairedSmoothColumnOrbit η g a X) =
        fun g X => evaluate (parameters g, X) := by
      funext g X
      exact orbit_eq_sum_terms η a g X
    exact heq.symm ▸ h
  exact OAI.RVM.contDiff_integral_smoothFamily pairedRotationHaar hfamily

#print axioms pairedPointwiseColumnAverage_contDiff

end
end FCP.BFSSP3AuxHardyG18HBD51
