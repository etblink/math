import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD31PairedCompactRotationGroup
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! The original orbital and Fock action of paired rotation triples on full L². -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD32
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2 coreToL2_ae coreToL2_dense)
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD20
open FCP.BFSSP3AuxHardyG18HBD30 FCP.BFSSP3AuxHardyG18HBD31
open scoped Matrix.Norms.L2Operator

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

private def orbitalIsometry (a : SpatialRotation) : Boson 2 ≃ₗᵢ[ℝ] Boson 2 :=
  Unitary.linearIsometryEquiv
    ⟨orbitalCLM (orbitalMatrix (a : Matrix SpaceIndex SpaceIndex ℝ)), by
      apply Unitary.mem_iff.mpr
      constructor
      · rw [← map_star orbitalCLM, ← map_mul orbitalCLM, ← orbitalMatrix_star,
          ← orbitalMatrix_mul, Unitary.mul_star_self_of_mem a.property, orbitalMatrix_one, map_one]
      · rw [← map_star orbitalCLM, ← map_mul orbitalCLM, ← orbitalMatrix_star,
          ← orbitalMatrix_mul, Unitary.star_mul_self_of_mem a.property, orbitalMatrix_one, map_one]⟩

private theorem orbitalIsometry_one (x : Boson 2) : orbitalIsometry 1 x = x := by
  change orbitalCLM (orbitalMatrix 1) x = x
  have h : orbitalCLM (orbitalMatrix 1) = 1 := by rw [orbitalMatrix_one, map_one]
  exact congrArg (fun T : Boson 2 →L[ℝ] Boson 2 => T x) h

private theorem orbitalIsometry_mul (a b : SpatialRotation) (x : Boson 2) :
    orbitalIsometry (a * b) x = orbitalIsometry b (orbitalIsometry a x) := by
  let A : Matrix SpaceIndex SpaceIndex ℝ := a
  let B : Matrix SpaceIndex SpaceIndex ℝ := b
  change orbitalCLM (orbitalMatrix (A * B)) x = orbitalCLM (orbitalMatrix B) (orbitalCLM (orbitalMatrix A) x)
  have h : orbitalCLM (orbitalMatrix (A * B)) =
      orbitalCLM (orbitalMatrix B) * orbitalCLM (orbitalMatrix A) := by
    rw [orbitalMatrix_mul, map_mul]
  exact congrArg (fun T : Boson 2 →L[ℝ] Boson 2 => T x) h

private theorem orbitalIsometry_plane (i : RotationIndex) (t : ℝ) (x : Boson 2) :
    orbitalIsometry (pairedRotationGenerator (i, t)).1 x = orbitalPlaneIsometry i.val t x := by
  change orbitalCLM (orbitalMatrix (realSpatialPlaneRotation i.val t)) x =
    (orbitalMatrix (realSpatialPlaneRotation i.val t)).toEuclideanLin x
  exact congrArg (fun f : Boson 2 →ₗ[ℝ] Boson 2 => f x)
    (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _)

private theorem orbitalMatrix_continuous :
    Continuous (fun a : SpatialRotation => orbitalMatrix (a : Matrix SpaceIndex SpaceIndex ℝ)) := by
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

private def orbitalMap (a : SpatialRotation) : C(Boson 2, Boson 2) :=
  ⟨orbitalIsometry a, (orbitalIsometry a).continuous⟩

set_option maxHeartbeats 600000 in
-- Allow elaboration of the ambient matrix and Euclidean topology in the uncurried evaluation.
private theorem orbitalMap_continuous : Continuous orbitalMap := by
  let args : SpatialRotation × Boson 2 → Matrix BosonLabel BosonLabel ℝ × Boson 2 :=
    fun p => (orbitalMatrix (p.1 : Matrix SpaceIndex SpaceIndex ℝ), p.2)
  let eval : Matrix BosonLabel BosonLabel ℝ × Boson 2 → Boson 2 :=
    fun (A, x) => orbitalCLM A x
  have hargs : Continuous args :=
    (orbitalMatrix_continuous.comp continuous_fst).prodMk continuous_snd
  have heval : Continuous eval :=
    Matrix.continuous_uncurry_toEuclideanCLM (n := BosonLabel) (𝕜 := ℝ)
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (eval ∘ args)
  exact heval.comp hargs

private def orbitalPullback (a : SpatialRotation) (v : FullL2 2) : FullL2 2 :=
  Lp.compMeasurePreserving (orbitalIsometry a) (orbitalIsometry a).measurePreserving v

/-- Apply the Fock factor after the right spatial pullback on the original full Hilbert space. -/
def pairedRotationL2 (g : RotationAmbient) : FullL2 2 →L[ℂ] FullL2 2 :=
  ((g.2.2 : Fermion 2 →L[ℂ] Fermion 2).compLpL 2 (volume : Measure (Boson 2))).comp
    ((Lp.compMeasurePreservingₗᵢ ℂ (orbitalIsometry g.1)
      (orbitalIsometry g.1).measurePreserving).toContinuousLinearMap)

private theorem pairedRotationL2_ae (g : RotationAmbient) (v : FullL2 2) :
    (pairedRotationL2 g v : Boson 2 → Fermion 2) =ᵐ[volume]
      fun x => (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) (v (orbitalIsometry g.1 x)) := by
  have hu := ContinuousLinearMap.coeFn_compLpL
    (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) (orbitalPullback g.1 v)
  have hb := Lp.coeFn_compMeasurePreserving v (orbitalIsometry g.1).measurePreserving
  filter_upwards [hu, hb] with x hx hb'
  exact hx.trans (congrArg (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) hb')

theorem pairedRotationL2_one (v : FullL2 2) : pairedRotationL2 1 v = v := by
  apply Lp.ext
  filter_upwards [pairedRotationL2_ae 1 v] with x hx
  rw [hx]
  change v (orbitalIsometry (1 : SpatialRotation) x) = v x
  exact congrArg (fun y : Boson 2 => v y) (orbitalIsometry_one x)

theorem pairedRotationL2_mul (g h : RotationAmbient) (v : FullL2 2) :
    pairedRotationL2 (g * h) v = pairedRotationL2 g (pairedRotationL2 h v) := by
  apply Lp.ext
  have hh := (pairedRotationL2_ae h v).comp_tendsto
    (orbitalIsometry g.1).measurePreserving.quasiMeasurePreserving.tendsto_ae
  filter_upwards [pairedRotationL2_ae (g * h) v,
    pairedRotationL2_ae g (pairedRotationL2 h v), hh] with x hmul hg hx
  rw [hmul, hg]
  change ((g.2.2 : Fermion 2 →L[ℂ] Fermion 2) *
    (h.2.2 : Fermion 2 →L[ℂ] Fermion 2)) (v (orbitalIsometry (g.1 * h.1) x)) =
    (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) (pairedRotationL2 h v (orbitalIsometry g.1 x))
  rw [orbitalIsometry_mul]
  exact (congrArg (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) hx).symm

private theorem pairedRotationL2_norm_le (g : RotationAmbient) (v : FullL2 2) :
    ‖pairedRotationL2 g v‖ ≤ ‖v‖ := by
  let : CompleteSpace (Fermion 2) :=
    PiLp.completeSpace 2 (fun _ : Fin (2 ^ (8 * colorDim 2)) => ℂ)
  let U := Unitary.linearIsometryEquiv g.2.2
  let z := orbitalPullback g.1 v
  change ‖(U.toContinuousLinearEquiv.toContinuousLinearMap).compLp z‖ ≤ ‖v‖
  have h := (U.toContinuousLinearEquiv.toContinuousLinearMap).norm_compLp_le z
  have hz : ‖z‖ = ‖v‖ := Lp.norm_compMeasurePreserving v (orbitalIsometry g.1).measurePreserving
  rw [← hz]
  simpa using h

theorem pairedRotationL2_norm (g : RotationAmbient) (v : FullL2 2) :
    ‖pairedRotationL2 g v‖ = ‖v‖ := by
  have h : pairedRotationL2 g⁻¹ (pairedRotationL2 g v) = v := by
    rw [← pairedRotationL2_mul, inv_mul_cancel, pairedRotationL2_one]
  exact le_antisymm (pairedRotationL2_norm_le g v)
    ((congrArg norm h).symm.le.trans (pairedRotationL2_norm_le g⁻¹ _))

theorem pairedRotationL2_strongContinuous (v : FullL2 2) :
    Continuous (fun g : RotationAmbient => pairedRotationL2 g v) := by
  have hboson : Continuous (fun a : SpatialRotation => orbitalPullback a v) := by
    have hmp (a : SpatialRotation) :
        MeasurePreserving (orbitalMap a) (volume : Measure (Boson 2)) volume :=
      (orbitalIsometry a).measurePreserving
    exact (continuous_const : Continuous (fun _ : SpatialRotation => v))
      |>.compMeasurePreservingLp orbitalMap_continuous hmp (by norm_num)
  let J : (Fermion 2 →L[ℂ] Fermion 2) →L[ℂ] (FullL2 2 →L[ℂ] FullL2 2) :=
    (ContinuousLinearMap.id ℂ (Fermion 2 →L[ℂ] Fermion 2)).compLpL₂
      2 (volume : Measure (Boson 2))
  have hfock : Continuous (fun g : RotationAmbient => (g.2.2 : Fermion 2 →L[ℂ] Fermion 2)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (J.continuous.comp hfock).clm_apply (hboson.comp continuous_fst)

theorem pairedRotationL2_generator (i : RotationIndex) (t : ℝ) (v : FullL2 2) :
    pairedRotationL2 (pairedRotationGenerator (i, t)) v = pairedPlaneL2Action i.val t v := by
  let g := pairedRotationGenerator (i, t)
  have h : (fun u : FullL2 2 => pairedRotationL2 g u) = fun u => pairedPlaneL2Action i.val t u := by
    apply (coreToL2_dense (N := 2)).equalizer (pairedRotationL2 g).continuous
      (pairedPlaneL2Action i.val t).continuous
    funext f
    change pairedRotationL2 g (coreToL2 f) = pairedPlaneL2Action i.val t (coreToL2 f)
    rw [pairedPlaneL2Action_core]
    apply Lp.ext
    have hf := (coreToL2_ae f).comp_tendsto
      (orbitalIsometry g.1).measurePreserving.quasiMeasurePreserving.tendsto_ae
    filter_upwards [pairedRotationL2_ae g (coreToL2 f), hf,
      coreToL2_ae (pairedPlaneCoreAction i.val t f)] with x hx hy hz
    rw [hx, hz]
    have harg : (coreToL2 f) (orbitalIsometry g.1 x) = f (orbitalPlaneIsometry i.val t x) :=
      hy.trans (congrArg (fun y : Boson 2 => f y) (orbitalIsometry_plane i t x))
    exact (congrArg (g.2.2 : Fermion 2 →L[ℂ] Fermion 2) harg).trans
      (pairedPlaneCoreAction_apply i.val t f x).symm
  exact congrFun h v

private theorem pairedRotationL2_generator_inv (i : RotationIndex) (t : ℝ) (v : FullL2 2) :
    pairedRotationL2 (pairedRotationGenerator (i, t))⁻¹ v =
      (pairedPlaneL2Action i.val t).symm v := by
  apply (pairedPlaneL2Action i.val t).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  calc
    _ = pairedRotationL2 (pairedRotationGenerator (i, t))
        (pairedRotationL2 (pairedRotationGenerator (i, t))⁻¹ v) :=
      (pairedRotationL2_generator i t _).symm
    _ = v := by rw [← pairedRotationL2_mul, mul_inv_cancel, pairedRotationL2_one]

theorem pairedRotationL2_word (w : List PairedPlaneStep) (v : FullL2 2) :
    pairedRotationL2 (pairedRotationWord w) v = pairedPlaneWordAction w v := by
  induction w with
  | nil =>
    exact pairedRotationL2_one v
  | cons s w ih =>
    rcases s with ⟨i, t, inverse⟩
    cases inverse
    · change pairedRotationL2 (pairedRotationGenerator (i, t) * pairedRotationWord w) v =
        pairedPlaneL2Action i.val t (pairedPlaneWordAction w v)
      rw [pairedRotationL2_mul, ih, pairedRotationL2_generator]
    · change pairedRotationL2 ((pairedRotationGenerator (i, t))⁻¹ * pairedRotationWord w) v =
        (pairedPlaneL2Action i.val t).symm (pairedPlaneWordAction w v)
      rw [pairedRotationL2_mul, ih, pairedRotationL2_generator_inv]

theorem pairedRotationL2_orbit_mem_wordClosure (g : pairedCompactRotationGroup)
    (u v : FullL2 2) :
    (pairedRotationL2 (g : RotationAmbient) u, pairedRotationL2 (g : RotationAmbient) v) ∈
      closure (Set.range fun w : List PairedPlaneStep =>
        (pairedPlaneWordAction w u, pairedPlaneWordAction w v)) := by
  simpa only [pairedRotationL2_word] using
    (pairedCompactRotation_eval_mem_wordClosure
      (fun a => (pairedRotationL2 a u, pairedRotationL2 a v))
      ((pairedRotationL2_strongContinuous u).prodMk (pairedRotationL2_strongContinuous v)) g)

#print axioms pairedRotationL2_one
#print axioms pairedRotationL2_mul
#print axioms pairedRotationL2_norm
#print axioms pairedRotationL2_strongContinuous
#print axioms pairedRotationL2_generator
#print axioms pairedRotationL2_word
#print axioms pairedRotationL2_orbit_mem_wordClosure
end
end FCP.BFSSP3AuxHardyG18HBD32
