import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD47SpinColumnHaarAverage

/-! Smooth orbit representatives for the original paired rotation triples. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD48
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2 coreToL2_ae)
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34 FCP.BFSSP3AuxHardyG18HBD47
open scoped BigOperators Matrix.Norms.L2Operator

private abbrev SpatialRotation := unitary (Matrix SpaceIndex SpaceIndex ℝ)
private abbrev BosonLabel := SpaceIndex × ColorIndex 2

local notation "orbitalCLM" => Matrix.toEuclideanCLM (n := BosonLabel) (𝕜 := ℝ)

private def orbitalMatrix (A : Matrix SpaceIndex SpaceIndex ℝ) : Matrix BosonLabel BosonLabel ℝ :=
  Matrix.blockDiagonal (fun _ : ColorIndex 2 => A.transpose)

private theorem orbitalMatrix_one : orbitalMatrix 1 = 1 := by
  rw [orbitalMatrix, Matrix.transpose_one]
  change Matrix.blockDiagonal (1 : ColorIndex 2 → Matrix SpaceIndex SpaceIndex ℝ) = 1
  exact Matrix.blockDiagonal_one

private theorem orbitalMatrix_mul (A B : Matrix SpaceIndex SpaceIndex ℝ) :
    orbitalMatrix (A * B) = orbitalMatrix B * orbitalMatrix A := by
  unfold orbitalMatrix
  rw [Matrix.transpose_mul]
  exact Matrix.blockDiagonal_mul (fun _ : ColorIndex 2 => B.transpose)
    (fun _ : ColorIndex 2 => A.transpose)

private theorem orbitalMatrix_star (A : Matrix SpaceIndex SpaceIndex ℝ) :
    orbitalMatrix (star A) = star (orbitalMatrix A) := by
  simp only [orbitalMatrix, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.blockDiagonal_transpose]

/-- The row action on the bosonic coordinates, with the matrix formula used by G18HBD32. -/
def pairedAmbientOrbitalIsometry (a : SpatialRotation) : Boson 2 ≃ₗᵢ[ℝ] Boson 2 :=
  Unitary.linearIsometryEquiv
    ⟨orbitalCLM (orbitalMatrix (a : Matrix SpaceIndex SpaceIndex ℝ)), by
      apply Unitary.mem_iff.mpr
      constructor
      · rw [← map_star orbitalCLM, ← map_mul orbitalCLM, ← orbitalMatrix_star,
          ← orbitalMatrix_mul, Unitary.mul_star_self_of_mem a.property, orbitalMatrix_one, map_one]
      · rw [← map_star orbitalCLM, ← map_mul orbitalCLM, ← orbitalMatrix_star,
          ← orbitalMatrix_mul, Unitary.star_mul_self_of_mem a.property, orbitalMatrix_one, map_one]⟩

/-- Pull a smooth column back along the orbital isometry and apply the Fock factor. -/
def pairedAmbientCoreAction (g : RotationAmbient) (f : SmoothCore 2) : SmoothCore 2 :=
  let R := pairedAmbientOrbitalIsometry g.1
  let orbital : SmoothCore 2 :=
    { toFun := fun X => f (R X)
      contDiff' := f.contDiff.comp R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
      hasCompactSupport' := f.hasCompactSupport.comp_homeomorph R.toHomeomorph
      tsupport_subset' := by intro X hX; trivial }
  TestFunction.postcompCLM (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) orbital

theorem pairedAmbientCoreAction_apply (g : RotationAmbient) (f : SmoothCore 2) (X : Boson 2) :
    pairedAmbientCoreAction g f X =
      (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) (f (pairedAmbientOrbitalIsometry g.1 X)) :=
  rfl

private theorem pairedAmbientL2_ae (g : RotationAmbient) (v : FullL2 2) :
    (pairedRotationL2 g v : Boson 2 → Fermion 2) =ᵐ[volume]
      fun x => (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) (v (pairedAmbientOrbitalIsometry g.1 x)) := by
  let R := pairedAmbientOrbitalIsometry g.1
  let w := Lp.compMeasurePreserving R R.measurePreserving v
  have hu := ContinuousLinearMap.coeFn_compLpL (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) w
  have hb := Lp.coeFn_compMeasurePreserving v R.measurePreserving
  filter_upwards [hu, hb] with x hx harg
  exact hx.trans (congrArg (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) harg)

theorem pairedAmbientCoreAction_coreToL2 (g : RotationAmbient) (f : SmoothCore 2) :
    coreToL2 (pairedAmbientCoreAction g f) = pairedRotationL2 g (coreToL2 f) := by
  apply Lp.ext
  have hf := (coreToL2_ae f).comp_tendsto
    (pairedAmbientOrbitalIsometry g.1).measurePreserving.quasiMeasurePreserving.tendsto_ae
  filter_upwards [coreToL2_ae (pairedAmbientCoreAction g f),
    pairedAmbientL2_ae g (coreToL2 f), hf] with X hc hg hx
  calc
    _ = pairedAmbientCoreAction g f X := hc
    _ = (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) (f (pairedAmbientOrbitalIsometry g.1 X)) :=
      pairedAmbientCoreAction_apply g f X
    _ = (g.2.2 : Fermion 2 →L[ℂ] Fermion 2)
        (coreToL2 f (pairedAmbientOrbitalIsometry g.1 X)) :=
      congrArg (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) hx.symm
    _ = _ := hg.symm

#print axioms pairedAmbientCoreAction_coreToL2

/-- The smooth orbit column with the inverse spin coefficients of G18HBD47. -/
def pairedSmoothColumnOrbit (η : SpinIndex → SmoothCore 2)
    (g : PairedRotationGroup) (a : SpinIndex) : SmoothCore 2 :=
  ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix ((g⁻¹ : PairedRotationGroup) : RotationAmbient) b a) : ℂ) •
    pairedAmbientCoreAction (g : RotationAmbient) (η b)

theorem pairedSpinColumnAverage_eq_integral_coreToL2
    (η : SpinIndex → SmoothCore 2) (a : SpinIndex) :
    pairedSpinColumnAverage (fun b => coreToL2 (η b)) a =
      ∫ g, coreToL2 (pairedSmoothColumnOrbit η g a) ∂pairedRotationHaar := by
  unfold pairedSpinColumnAverage
  apply integral_congr_ae
  filter_upwards with g
  symm
  change coreToL2 (pairedSmoothColumnOrbit η g a) =
    ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix ((g⁻¹ : PairedRotationGroup) : RotationAmbient) b a) : ℂ) •
      pairedRotationL2 (g : RotationAmbient) (coreToL2 (η b))
  simp only [pairedSmoothColumnOrbit, map_sum, map_smul, pairedAmbientCoreAction_coreToL2]

#print axioms pairedSpinColumnAverage_eq_integral_coreToL2

theorem pairedSmoothColumnOrbit_eq_zero_outside (η : SpinIndex → SmoothCore 2) (R : ℝ)
    (hη : ∀ (b : SpinIndex) (X : Boson 2), R < ‖X‖ → η b X = 0)
    (g : PairedRotationGroup) (a : SpinIndex) (X : Boson 2) (hX : R < ‖X‖) :
    pairedSmoothColumnOrbit η g a X = 0 := by
  let ev : SmoothCore 2 →ₗ[ℂ] Fermion 2 :=
    { toFun := fun f => f X
      map_add' := fun f k => rfl
      map_smul' := fun c f => rfl }
  change ev (∑ b : SpinIndex,
    (↑(pairedRotationSpinMatrix ((g⁻¹ : PairedRotationGroup) : RotationAmbient) b a) : ℂ) •
      pairedAmbientCoreAction (g : RotationAmbient) (η b)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [map_smul]
  change (↑(pairedRotationSpinMatrix ((g⁻¹ : PairedRotationGroup) : RotationAmbient) b a) : ℂ) •
    pairedAmbientCoreAction (g : RotationAmbient) (η b) X = 0
  have hR : R < ‖pairedAmbientOrbitalIsometry (g : RotationAmbient).1 X‖ :=
    by simpa only [(pairedAmbientOrbitalIsometry (g : RotationAmbient).1).norm_map] using hX
  rw [pairedAmbientCoreAction_apply, hη b _ hR, map_zero, smul_zero]

#print axioms pairedSmoothColumnOrbit_eq_zero_outside
end
end FCP.BFSSP3AuxHardyG18HBD48
