import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD46SmoothColumnTurns
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD36RegulatedCoreCoefficients

/-! Scalar reciprocal mass on the original covariant smooth column. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD68B
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxR0AOriginalRadialScalar
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18B FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18D
open FCP.BFSSP3AuxHardyG18F FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD45 FCP.BFSSP3AuxHardyG18HBD46
open scoped BigOperators

private theorem inner_of_same_norm {W H : Type*} [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (L R : W →ₗ[ℂ] H)
    (h : ∀ x, ‖L x‖ = ‖R x‖) (x y : W) :
    inner ℂ (L x) (L y) = inner ℂ (R x) (R y) := by
  simp only [inner_eq_sum_norm_sq_div_four, ← map_add L, ← map_add R,
    ← map_sub L, ← map_sub R, ← map_smul L, ← map_smul R, h]

private def columnGram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : SpinIndex → H) : CMat := fun a b => inner ℂ (v a) (v b)

private theorem columnGram_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : CMat) (v : SpinIndex → H) :
    columnGram (fun a => ∑ b : SpinIndex, S b a • v b) =
      S.conjTranspose * (columnGram v * S) := by
  apply Matrix.ext
  intro a b
  change inner ℂ (∑ i : SpinIndex, S i a • v i) (∑ j : SpinIndex, S j b • v j) = _
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum, columnGram]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [starRingEnd_apply]
  ring

private theorem cast_norm_sq_eq_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : (↑(‖x‖ ^ 2) : ℂ) = inner ℂ x x :=
  (Complex.ofReal_pow _ _).trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm

private theorem norm_sq_of_scalar_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : SpinIndex → H) (z : ℂ) (hz : columnGram v = z • (1 : CMat))
    (w : SpinIndex → ℂ) (a : SpinIndex) :
    ‖∑ b : SpinIndex, w b • v b‖ ^ 2 = (∑ b : SpinIndex, ‖w b‖ ^ 2) * ‖v a‖ ^ 2 := by
  let S : CMat := fun b _ => w b
  have hdiag : inner ℂ (v a) (v a) = z := by
    have h := congrArg (fun A : CMat => A a a) hz
    simpa only [columnGram, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h
  have hval := congrArg (fun A : CMat => A a a) (columnGram_mul S v)
  change inner ℂ (∑ b : SpinIndex, w b • v b) (∑ b : SpinIndex, w b • v b) =
    (S.conjTranspose * (columnGram v * S)) a a at hval
  rw [hz, smul_mul_assoc, one_mul, mul_smul_comm] at hval
  have hw (b : SpinIndex) : star (w b) * w b = (↑(‖w b‖ ^ 2) : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hcoeff : (S.conjTranspose * S) a a = ∑ b : SpinIndex, (↑(‖w b‖ ^ 2) : ℂ) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [Matrix.conjTranspose_apply]
    exact hw b
  rw [Matrix.smul_apply, smul_eq_mul, hcoeff] at hval
  apply Complex.ofReal_injective
  rw [cast_norm_sq_eq_inner, hval, ← hdiag, ← cast_norm_sq_eq_inner, Complex.ofReal_mul,
    Complex.ofReal_sum, mul_comm]

/-- An invariant squared norm of a linear observation has scalar spin compression. -/
theorem column_norm_sq_of_half_turns {W H : Type*} [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (M : AlgebraData 2)
    (L : W →ₗ[ℂ] H) (T : SpaceIndex → W →ₗ[ℂ] W) (η : SpinIndex → W)
    (hn : ∀ i : SpaceIndex, i ≠ 8 → ∀ f, ‖L (T i f)‖ = ‖L f‖)
    (hc : ∀ i : SpaceIndex, i ≠ 8 → ∀ a, T i (η a) =
      ∑ b : SpinIndex, halfSpin M i b a • η b)
    (w : SpinIndex → ℂ) (a : SpinIndex) :
    ‖L (∑ b : SpinIndex, w b • η b)‖ ^ 2 =
      (∑ b : SpinIndex, ‖w b‖ ^ 2) * ‖L (η a)‖ ^ 2 := by
  let v (b : SpinIndex) := L (η b)
  let A := columnGram v
  have hcomm (i : SpaceIndex) :
      A * (M.gamma i * M.gamma 8).map Complex.ofReal =
        (M.gamma i * M.gamma 8).map Complex.ofReal * A := by
    change A * halfSpin M i = halfSpin M i * A
    by_cases hi : i = 8
    · subst i
      have h8 : halfSpin M 8 = 1 := by
        simpa [quarterSpin] using (quarterSpin_sq M (8 : SpaceIndex)).symm
      rw [h8, mul_one, one_mul]
    · have hcol (b : SpinIndex) : L (T i (η b)) = ∑ c : SpinIndex, halfSpin M i c b • v c := by
        rw [hc i hi b, map_sum]
        simp only [map_smul, v]
      have hGram : A = columnGram (fun b => ∑ c : SpinIndex, halfSpin M i c b • v c) := by
        apply Matrix.ext
        intro b c
        change inner ℂ (L (η b)) (L (η c)) = inner ℂ
          (∑ d : SpinIndex, halfSpin M i d b • v d) (∑ d : SpinIndex, halfSpin M i d c • v d)
        rw [← hcol b, ← hcol c]
        exact (inner_of_same_norm (L.comp (T i)) L (hn i hi) (η b) (η c)).symm
      have hcov := hGram.trans (columnGram_mul (halfSpin M i) v)
      exact commutes_of_conjugation A (halfSpin M i) hcov (halfSpin_unitary M i)
  obtain ⟨z, hz⟩ := complex_star_commutant_scalar M.gamma M.gamma_clifford A hcomm
  rw [map_sum]
  simpa only [map_smul, v] using norm_sq_of_scalar_gram v z hz w a

#print axioms column_norm_sq_of_half_turns

private theorem reciprocal_plane_norm {ε : ℝ} (hε : 0 < ε) (i : SpaceIndex) (t : ℝ)
    (f : SmoothCore 2) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 (pairedPlaneCoreAction i t f))‖ =
      ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [originalRegulatedReciprocal_core_norm_sq hε, originalRegulatedReciprocal_core_norm_sq hε]
  let R := orbitalPlaneIsometry i t
  let g (X : Boson 2) := regulatedHardyWeight ε X * ‖f X‖ ^ 2
  have hp : (fun X : Boson 2 => regulatedHardyWeight ε X * ‖pairedPlaneCoreAction i t f X‖ ^ 2) =
      fun X => g (R X) := by
    funext X
    have hw : regulatedHardyWeight ε (R X) = regulatedHardyWeight ε X := by
      simp only [regulatedHardyWeight, originalRadialWeight_sq, R.norm_map]
    simp only [g, hw, pairedPlaneCoreAction_apply, LinearIsometryEquiv.norm_map, R]
  rw [hp]
  exact R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding g

attribute [local irreducible] pairedAlgebraData originalReciprocalFullL2CLM

theorem pairedReciprocal_column_norm_sq {ε : ℝ} (hε : 0 < ε)
    (η : SpinIndex → SmoothCore 2) (hc : PairedSmoothColumnIntertwines η)
    (w : SpinIndex → ℂ) (a : SpinIndex) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 (∑ b : SpinIndex, w b • η b))‖ ^ 2 =
      (∑ b : SpinIndex, ‖w b‖ ^ 2) * ‖originalReciprocalFullL2CLM hε (coreToL2 (η a))‖ ^ 2 := by
  let L : SmoothCore 2 →ₗ[ℂ] FullL2 2 := (originalReciprocalFullL2CLM hε).toLinearMap.comp coreToL2
  let T (i : SpaceIndex) := (pairedPlaneCoreAction i Real.pi).toLinearMap
  have hcol (i : SpaceIndex) (hi : i ≠ 8) (b : SpinIndex) : T i (η b) =
      ∑ c : SpinIndex, halfSpin pairedAlgebraData i c b • η c := by
    apply DFunLike.ext
    intro X
    change pairedPlaneCoreAction i Real.pi (η b) X = _
    rw [pairedPlaneCoreAction_apply, orbitalPlaneIsometry_pi]
    simpa only [halfFiber, momentColumn, _root_.sum_apply, IsSMulApply.smul_apply] using
      pairedSmoothColumn_half_turn η hc i hi b X
  exact column_norm_sq_of_half_turns pairedAlgebraData L T η
    (fun i _ f => reciprocal_plane_norm hε i Real.pi f) hcol w a

#print axioms pairedReciprocal_column_norm_sq
end
end FCP.BFSSP3AuxHardyG18HBD68B
