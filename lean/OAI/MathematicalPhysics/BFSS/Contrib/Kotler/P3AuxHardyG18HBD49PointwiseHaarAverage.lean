import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD48SmoothColumnOrbit
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Continuity of the original smooth column orbit and its pointwise Haar integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD49
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD33
open FCP.BFSSP3AuxHardyG18HBD34 FCP.BFSSP3AuxHardyG18HBD48
open scoped BigOperators Matrix.Norms.L2Operator

attribute [local instance] pairedRotationAmbient_topologicalGroup pairedCompactRotationGroup_compact

private abbrev SpatialRotation := unitary (Matrix SpaceIndex SpaceIndex ℝ)
private abbrev BosonLabel := SpaceIndex × ColorIndex 2

private def spatialBlock (a : SpatialRotation) : Matrix BosonLabel BosonLabel ℝ :=
  Matrix.blockDiagonal (fun _ : ColorIndex 2 => (a : Matrix SpaceIndex SpaceIndex ℝ).transpose)

private theorem spatialBlock_continuous : Continuous spatialBlock := by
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

set_option maxHeartbeats 600000 in
private theorem pairedOrbital_uncurry_continuous :
    Continuous (fun p : SpatialRotation × Boson 2 =>
      pairedAmbientOrbitalIsometry p.1 p.2) := by
  let args : SpatialRotation × Boson 2 → Matrix BosonLabel BosonLabel ℝ × Boson 2 :=
    fun p => (spatialBlock p.1, p.2)
  let eval : Matrix BosonLabel BosonLabel ℝ × Boson 2 → Boson 2 :=
    fun (A, x) => Matrix.toEuclideanCLM (n := BosonLabel) (𝕜 := ℝ) A x
  have hargs : Continuous args :=
    (spatialBlock_continuous.comp continuous_fst).prodMk continuous_snd
  have heval : Continuous eval :=
    Matrix.continuous_uncurry_toEuclideanCLM (n := BosonLabel) (𝕜 := ℝ)
  change Continuous (eval ∘ args)
  exact heval.comp hargs

set_option maxHeartbeats 600000 in
private theorem pairedAmbientCoreAction_uncurry_continuous (f : SmoothCore 2) :
    Continuous (fun p : RotationAmbient × Boson 2 => pairedAmbientCoreAction p.1 f p.2) := by
  have hSpatial : Continuous (fun g : RotationAmbient => g.1) := continuous_fst
  have hOrbitalArgs : Continuous (fun p : RotationAmbient × Boson 2 => (p.1.1, p.2)) :=
    (hSpatial.comp continuous_fst).prodMk continuous_snd
  have hR : Continuous (fun p : RotationAmbient × Boson 2 =>
      pairedAmbientOrbitalIsometry p.1.1 p.2) :=
    pairedOrbital_uncurry_continuous.comp hOrbitalArgs
  have hFock : Continuous (fun p : RotationAmbient × Boson 2 =>
      (p.1.2.2 : Fermion 2 →L[ℂ] Fermion 2)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  simp only [pairedAmbientCoreAction_apply]
  exact hFock.clm_apply (f.continuous.comp hR)

theorem pairedSmoothColumnOrbit_jointContinuous (η : SpinIndex → SmoothCore 2) (a : SpinIndex) :
    Continuous (fun p : PairedRotationGroup × Boson 2 => pairedSmoothColumnOrbit η p.1 a p.2) := by
  have hs : Continuous pairedRotationSpinMatrix :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hi : Continuous (fun p : PairedRotationGroup × Boson 2 =>
      pairedRotationSpinMatrix ((p.1⁻¹ : PairedRotationGroup) : RotationAmbient)) :=
    hs.comp (continuous_subtype_val.comp (continuous_inv.comp continuous_fst))
  have hF (b : SpinIndex) : Continuous (fun p : PairedRotationGroup × Boson 2 =>
      pairedAmbientCoreAction (p.1 : RotationAmbient) (η b) p.2) :=
    (pairedAmbientCoreAction_uncurry_continuous (η b)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hEval (p : PairedRotationGroup × Boson 2) :
      pairedSmoothColumnOrbit η p.1 a p.2 =
        ∑ b : SpinIndex,
          (↑(pairedRotationSpinMatrix ((p.1⁻¹ : PairedRotationGroup) : RotationAmbient) b a) : ℂ) •
            pairedAmbientCoreAction (p.1 : RotationAmbient) (η b) p.2 := by
    let ev : SmoothCore 2 →ₗ[ℂ] Fermion 2 :=
      { toFun := fun f => f p.2
        map_add' := fun f g => rfl
        map_smul' := fun c f => rfl }
    change ev (∑ b : SpinIndex,
      (↑(pairedRotationSpinMatrix ((p.1⁻¹ : PairedRotationGroup) : RotationAmbient) b a) : ℂ) •
        pairedAmbientCoreAction (p.1 : RotationAmbient) (η b)) = _
    simp only [map_sum, map_smul]
    rfl
  simp only [hEval]
  refine continuous_finsetSum Finset.univ fun b _ => ?_
  exact (Complex.continuous_ofReal.comp ((continuous_apply a).comp ((continuous_apply b).comp hi))).smul (hF b)

#print axioms pairedSmoothColumnOrbit_jointContinuous

/-- Average the orbit in the original Fock fiber at each bosonic coordinate. -/
def pairedPointwiseColumnAverage (η : SpinIndex → SmoothCore 2) (a : SpinIndex) :
    Boson 2 → Fermion 2 :=
  fun X => ∫ g, pairedSmoothColumnOrbit η g a X ∂pairedRotationHaar

set_option maxHeartbeats 600000 in
theorem pairedPointwiseColumnAverage_continuous (η : SpinIndex → SmoothCore 2) (a : SpinIndex) :
    Continuous (pairedPointwiseColumnAverage η a) := by
  have hOrbit := pairedSmoothColumnOrbit_jointContinuous η a
  have hSlice (X : Boson 2) : Continuous (fun g : PairedRotationGroup =>
      pairedSmoothColumnOrbit η g a X) := by
    have hConst : Continuous (fun _ : PairedRotationGroup => X) := continuous_const
    have hPair : Continuous (fun g : PairedRotationGroup => (g, X)) :=
      continuous_id.prodMk hConst
    exact hOrbit.comp hPair
  let F : Boson 2 → C(PairedRotationGroup, Fermion 2) := fun X =>
    ⟨fun g => pairedSmoothColumnOrbit η g a X, hSlice X⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Boson 2 × PairedRotationGroup => pairedSmoothColumnOrbit η p.2 a p.1)
    have hSwap : Continuous (fun p : Boson 2 × PairedRotationGroup => (p.2, p.1)) :=
      continuous_snd.prodMk continuous_fst
    exact hOrbit.comp hSwap
  let J : C(PairedRotationGroup, Fermion 2) →L[ℂ] Lp (Fermion 2) 1 pairedRotationHaar :=
    ContinuousMap.toLp 1 pairedRotationHaar ℂ
  have hIntegral : Continuous (fun f : Lp (Fermion 2) 1 pairedRotationHaar =>
      ∫ g, f g ∂pairedRotationHaar) := MeasureTheory.continuous_integral
  have hInt : Continuous (fun X : Boson 2 => ∫ g, J (F X) g ∂pairedRotationHaar) :=
    hIntegral.comp (J.continuous.comp hF)
  have heq : (fun X : Boson 2 => ∫ g, J (F X) g ∂pairedRotationHaar) =
      pairedPointwiseColumnAverage η a := by
    funext X
    apply integral_congr_ae
    exact ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) pairedRotationHaar (F X)
  rw [← heq]
  exact hInt

#print axioms pairedPointwiseColumnAverage_continuous

end
end FCP.BFSSP3AuxHardyG18HBD49
