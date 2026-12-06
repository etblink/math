import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD19PairedChargeCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD20PairedPlaneL2Action
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68AHighestSpinorHardy
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68BReciprocalMassCompression

/-! Scalar compression of the original core energy and the resulting single-column estimate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD68C
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18F FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD19 FCP.BFSSP3AuxHardyG18HBD20
open FCP.BFSSP3AuxHardyG18HBD35 FCP.BFSSP3AuxHardyG18HBD45 FCP.BFSSP3AuxHardyG18HBD46
open FCP.BFSSP3AuxHardyG18HBD67A FCP.BFSSP3AuxHardyG18HBD68A FCP.BFSSP3AuxHardyG18HBD68B
open scoped BigOperators

private theorem sum_inner_real_mix {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Matrix ι ι ℝ) (hS : S * S.transpose = 1) (v : ι → E) :
    (∑ a, inner ℂ (∑ b, (S b a : ℂ) • v b) (∑ c, (S c a : ℂ) • v c)) =
      ∑ b, inner ℂ (v b) (v b) := by
  have hcontract (b c : ι) :
      (∑ a, (S b a : ℂ) * (S c a : ℂ)) = if b = c then 1 else 0 := by
    have h := congrArg (fun A : Matrix ι ι ℝ => A b c) hS
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    calc
      _ = ∑ a, (↑(S b a * S c a) : ℂ) := by
        simp only [Complex.ofReal_mul]
      _ = (↑(∑ a, S b a * S c a) : ℂ) := by rw [Complex.ofReal_sum]
      _ = _ := by rw [h]; split_ifs <;> simp
  calc
    _ = ∑ a, ∑ b, ∑ c, ((S b a : ℂ) * (S c a : ℂ)) * inner ℂ (v b) (v c) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_assoc]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      exact mul_left_comm _ _ _
    _ = ∑ b, ∑ c, ∑ a, ((S b a : ℂ) * (S c a : ℂ)) * inner ℂ (v b) (v c) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [← Finset.sum_mul, hcontract, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]

attribute [local irreducible] pairedAlgebraData

/-- Orthogonal spin mixing and unitary orbital–Fock action preserve the original charge energy. -/
theorem pairedPlaneCoreAction_coreForm (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (f : SmoothCore 2) :
    pairedAlgebraData.coreForm (pairedPlaneCoreAction i t f) = pairedAlgebraData.coreForm f := by
  let S := realSpinPlaneRotation pairedAlgebraData i t
  let T := pairedPlaneCoreAction i t
  let v (b : SpinIndex) := coreToL2 (pairedAlgebraData.charge b (T f))
  have hm (a : SpinIndex) :
      coreToL2 (T (pairedAlgebraData.charge a f)) = ∑ b, (S b a : ℂ) • v b := by
    change coreToL2 (pairedPlaneCoreAction i t (pairedAlgebraData.charge a f)) = _
    rw [pairedCharge_covariance i hi t a f, map_sum]
    simp only [map_smul, S, v, T]
  have h := sum_inner_real_mix S (realSpinPlaneRotation_orthogonal pairedAlgebraData i t).2 v
  simp only [← hm, T, pairedPlaneCoreAction_inner] at h
  have hre := congrArg Complex.re h
  have hnorm (x : FullL2 2) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) x
  simp only [Complex.re_sum, hnorm] at hre
  unfold coreForm
  congr 1
  simpa only [v, T] using hre.symm

#print axioms pairedPlaneCoreAction_coreForm

private def energyColumn : SmoothCore 2 →ₗ[ℂ] PiLp 2 (fun _ : SpinIndex => FullL2 2) :=
  (WithLp.linearEquiv 2 ℂ (SpinIndex → FullL2 2)).symm.toLinearMap.comp pairedAlgebraData.chargeVector

private theorem coreForm_energyColumn (f : SmoothCore 2) :
    pairedAlgebraData.coreForm f = (1 / 16 : ℝ) * ‖energyColumn f‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- Every original column has the same energy, with scalar compression for arbitrary coefficients. -/
theorem pairedCoreForm_column (η : SpinIndex → SmoothCore 2) (hc : PairedSmoothColumnIntertwines η)
    (w : SpinIndex → ℂ) (a : SpinIndex) :
    pairedAlgebraData.coreForm (∑ b : SpinIndex, w b • η b) =
      (∑ b : SpinIndex, ‖w b‖ ^ 2) * pairedAlgebraData.coreForm (η a) := by
  let T (i : SpaceIndex) := (pairedPlaneCoreAction i Real.pi).toLinearMap
  have hn (i : SpaceIndex) (hi : i ≠ 8) (f : SmoothCore 2) :
      ‖energyColumn (T i f)‖ = ‖energyColumn f‖ := by
    have h := pairedPlaneCoreAction_coreForm i hi Real.pi f
    change pairedAlgebraData.coreForm (T i f) = pairedAlgebraData.coreForm f at h
    simp only [coreForm_energyColumn] at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact mul_left_cancel₀ (by norm_num : (1 / 16 : ℝ) ≠ 0) h
  have hcol (i : SpaceIndex) (hi : i ≠ 8) (b : SpinIndex) : T i (η b) =
      ∑ c : SpinIndex, halfSpin pairedAlgebraData i c b • η c := by
    apply DFunLike.ext
    intro X
    change pairedPlaneCoreAction i Real.pi (η b) X = _
    rw [pairedPlaneCoreAction_apply, orbitalPlaneIsometry_pi]
    simpa only [halfFiber, momentColumn, _root_.sum_apply, IsSMulApply.smul_apply] using
      pairedSmoothColumn_half_turn η hc i hi b X
  rw [coreForm_energyColumn, coreForm_energyColumn,
    column_norm_sq_of_half_turns pairedAlgebraData energyColumn T η hn hcol w a]
  ring

#print axioms pairedCoreForm_column

attribute [local irreducible] fourPlaneHighestSpinor originalReciprocalFullL2CLM

/-- Cancel the positive squared coefficient norm to recover the same regulated bound on each column. -/
theorem pairedSmoothColumn_regulatedHardy {ε : ℝ} (hε : 0 < ε)
    (η : SpinIndex → SmoothCore 2) (hc : PairedSmoothColumnIntertwines η) (a : SpinIndex) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 (η a))‖ ^ 2 ≤
      regulatedHardyConstant * pairedAlgebraData.coreForm (η a) := by
  have hpos : 0 < ∑ b : SpinIndex, ‖fourPlaneHighestSpinor b‖ ^ 2 := by
    have hle : ‖fourPlaneHighestSpinor (8 : SpinIndex)‖ ^ 2 ≤
        ∑ b : SpinIndex, ‖fourPlaneHighestSpinor b‖ ^ 2 :=
      Finset.single_le_sum (fun b _ => sq_nonneg ‖fourPlaneHighestSpinor b‖) (Finset.mem_univ _)
    rw [fourPlaneHighestSpinor_coord_eight, norm_one, one_pow] at hle
    exact lt_of_lt_of_le (by norm_num) hle
  have hh := pairedHighestSpinor_regulatedHardy hε η hc
  dsimp only at hh
  rw [pairedReciprocal_column_norm_sq hε η hc fourPlaneHighestSpinor a,
    pairedCoreForm_column η hc fourPlaneHighestSpinor a, mul_left_comm regulatedHardyConstant] at hh
  exact (mul_le_mul_iff_right₀ hpos).mp hh

#print axioms pairedSmoothColumn_regulatedHardy
end
end FCP.BFSSP3AuxHardyG18HBD68C
