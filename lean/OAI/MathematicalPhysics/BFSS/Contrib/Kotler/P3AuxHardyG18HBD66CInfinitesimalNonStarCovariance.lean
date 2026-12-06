import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD65InfinitesimalStarCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD66AOriginalFockTransport
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD66BOriginalOrbitalTransport

/-! Conjugate the original star-plane differential identity and cancel the spin factor. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD66C
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD61 FCP.BFSSP3AuxHardyG18HBD63
open FCP.BFSSP3AuxHardyG18HBD65 FCP.BFSSP3AuxHardyG18HBD66A FCP.BFSSP3AuxHardyG18HBD66B
open FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant
open scoped BigOperators Matrix.Norms.Operator

private def spinRight {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module ℝ V]
    (v : ι → V) (S : Matrix ι ι ℝ) (a : ι) : V :=
  ∑ b, S b a • v b

private theorem spinRight_one {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module ℝ V] (v : ι → V) : spinRight v 1 = v := by
  funext a
  simp [spinRight, Matrix.one_apply, ite_smul]

private theorem spinRight_mul {ι V : Type*} [Fintype ι] [AddCommMonoid V] [Module ℝ V]
    (v : ι → V) (S T : Matrix ι ι ℝ) : spinRight (spinRight v S) T = spinRight v (S * T) := by
  funext a
  calc
    _ = ∑ q, ∑ p, (S p q * T q a) • v p := by
      simp only [spinRight, Finset.smul_sum, smul_smul, mul_comm]
    _ = ∑ p, ∑ q, (S p q * T q a) • v p := Finset.sum_comm
    _ = _ := by simp only [spinRight, Matrix.mul_apply, Finset.sum_smul]

private theorem cancelSpinFactor {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module ℝ V] (u v : ι → V) (S A B : Matrix ι ι ℝ)
    (horth : S * S.transpose = 1) (hcoeff : S * A * S.transpose = B)
    (h : spinRight u S = spinRight (spinRight v S) A) : u = spinRight v B := by
  calc
    u = spinRight u (S * S.transpose) := by rw [horth, spinRight_one]
    _ = spinRight (spinRight u S) S.transpose := (spinRight_mul u S S.transpose).symm
    _ = spinRight (spinRight (spinRight v S) A) S.transpose :=
      congrArg (fun w => spinRight w S.transpose) h
    _ = _ := by rw [spinRight_mul v S A, spinRight_mul v (S * A) S.transpose, hcoeff]

private theorem spinRight_map {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (F : V →L[ℝ] V) (v : ι → V) (S : Matrix ι ι ℝ) (a : ι) :
    F (spinRight v S a) = spinRight (fun b => F (v b)) S a := by
  simp only [spinRight, map_sum, map_smul]

private theorem spinRight_hasDerivAt {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (v : ι → ℝ → V) (d : ι → V) (S : Matrix ι ι ℝ) (a : ι)
    (h : ∀ b, HasDerivAt (v b) (d b) 0) :
    HasDerivAt (fun t => spinRight (fun b => v b t) S a) (spinRight d S a) 0 := by
  exact HasDerivAt.fun_sum (fun b _ => (h b).const_smul (S b a))

private theorem quarterTurn_spinGenerator (i j : SpaceIndex) (hi : i ≠ 8) (hj : j ≠ 8)
    (hij : i ≠ j) :
    realSpinPlaneRotation pairedAlgebraData j (Real.pi / 2) *
        pairedAlgebraData.sourceSpinPlaneGenerator i 8 *
        (realSpinPlaneRotation pairedAlgebraData j (Real.pi / 2)).transpose =
      pairedAlgebraData.sourceSpinPlaneGenerator i j := by
  have hhalf (k l : SpaceIndex) :
      (Matrix.of fun a b => pairedAlgebraData.sourceSpinPlaneGenerator k l a b / 2) =
        (1 / 2 : ℝ) • pairedAlgebraData.sourceSpinPlaneGenerator k l := by
    apply Matrix.ext
    intro a b
    change pairedAlgebraData.sourceSpinPlaneGenerator k l a b / 2 =
      (1 / 2 : ℝ) * pairedAlgebraData.sourceSpinPlaneGenerator k l a b
    ring
  have h := quarterTurn_generator_coefficient pairedAlgebraData i j hi hj hij
  rw [hhalf i 8, hhalf i j, mul_smul_comm, smul_mul_assoc] at h
  have hscale := congrArg (fun A : GammaMatrix => (2 : ℝ) • A) h
  simpa only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] using hscale

attribute [local irreducible] planeK originalColorQuadratic

theorem pairedInfinitesimalNonStarColumn (η : SpinIndex → SmoothCore 2)
    (hc : PairedSmoothColumnIntertwines η) (i j : SpaceIndex) (hi : i ≠ 8) (hj : j ≠ 8)
    (hij : i ≠ j) (a : SpinIndex) (X : Boson 2) :
    originalColorQuadratic (Matrix.of fun b c =>
        pairedAlgebraData.sourceSpinPlaneGenerator i j b c / 2) (η a X) +
      fderiv ℝ (η a : Boson 2 → Fermion 2) X (nonStarOrbitalVelocity i j X) =
      ∑ b : SpinIndex, pairedAlgebraData.sourceSpinPlaneGenerator i j b a • η b X := by
  let q := orbitalPlaneIsometry j (Real.pi / 2)
  let U := planeUnitary pairedAlgebraData j (Real.pi / 2)
  let F := (U : Op).restrictScalars ℝ
  let S := realSpinPlaneRotation pairedAlgebraData j (Real.pi / 2)
  let A := pairedAlgebraData.sourceSpinPlaneGenerator i 8
  let B := pairedAlgebraData.sourceSpinPlaneGenerator i j
  let K : Op := originalColorQuadratic (Matrix.of fun b c => B b c / 2)
  let KR := K.restrictScalars ℝ
  let v (Y : Boson 2) (b : SpinIndex) := η b Y
  let p (t : ℝ) := orbitalPlaneIsometry i t (q X)
  let z (t : ℝ) := q.symm (p t)
  let d (b : SpinIndex) :=
    fderiv ℝ (η b : Boson 2 → Fermion 2) X (nonStarOrbitalVelocity i j X)
  let r (b : SpinIndex) := fderiv ℝ (η b : Boson 2 → Fermion 2) (q X) (orbitalVelocity i (q X))
  have hCov (Y : Boson 2) (b : SpinIndex) : F (v (q Y) b) = spinRight (v Y) S b := by
    have h := pairedPlaneColumn_pointwise η hc ⟨j, hj⟩ (Real.pi / 2) b Y
    change F (v (q Y) b) = momentColumn (fun c Z => η c Z) (fun c => (↑(S c b) : ℂ)) Y at h
    simpa only [spinRight, momentColumn, Complex.coe_smul, v] using h
  have hOrb (b : SpinIndex) : F (r b) = spinRight d S b := by
    have hl := F.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (movingSmoothColumn_hasDerivAt_zero (η b) i (q X))
    change HasDerivAt (fun t : ℝ => F (v (p t) b)) (F (r b)) 0 at hl
    have hr : HasDerivAt (fun t : ℝ => spinRight (v (z t)) S b) (spinRight d S b) 0 :=
      spinRight_hasDerivAt (fun c t => v (z t) c) d S b (fun c =>
        movingNonStarSmoothColumn_hasDerivAt_zero (η c) i j hi hj hij X)
    have heq : (fun t : ℝ => F (v (p t) b)) = (fun t : ℝ => spinRight (v (z t)) S b) := by
      funext t
      simpa only [z, q.apply_symm_apply] using hCov (z t) b
    rw [heq] at hl
    exact hl.unique hr
  have hK : (U : Op) * planeK pairedAlgebraData i * star (U : Op) = K :=
    pairedNonStarFockGenerator i j hi hj hij
  have hKU : K * (U : Op) = (U : Op) * planeK pairedAlgebraData i := by
    rw [← hK, mul_assoc ((U : Op) * planeK pairedAlgebraData i),
      Unitary.star_mul_self_of_mem U.property, mul_one]
  have hKU_apply (w : Fermion 2) : KR (F w) = F (planeK pairedAlgebraData i w) :=
    congrArg (fun T : Op => T w) hKU
  have hstar (b : SpinIndex) : planeK pairedAlgebraData i (v (q X) b) + r b =
      spinRight (v (q X)) A b := by
    simpa only [spinRight, momentColumn, Complex.coe_smul, v] using
      pairedInfinitesimalStarColumn η hc ⟨i, hi⟩ b (q X)
  have htransport : spinRight (fun b => KR (v X b) + d b) S = spinRight (spinRight (v X) S) A := by
    funext b
    have h := congrArg (fun w : Fermion 2 => F w) (hstar b)
    change F (planeK pairedAlgebraData i (v (q X) b) + r b) = F (spinRight (v (q X)) A b) at h
    rw [map_add, ← hKU_apply (v (q X) b), hCov X b, hOrb b, spinRight_map F (v (q X)) A b,
      show (fun c => F (v (q X) c)) = spinRight (v X) S from funext (hCov X)] at h
    calc
      _ = KR (spinRight (v X) S b) + spinRight d S b := by
        simp only [spinRight, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
      _ = _ := h
  have h := cancelSpinFactor (fun b => KR (v X b) + d b) (v X) S A B
    (realSpinPlaneRotation_orthogonal pairedAlgebraData j (Real.pi / 2)).2
    (quarterTurn_spinGenerator i j hi hj hij) htransport
  exact congrFun h a

#print axioms pairedInfinitesimalNonStarColumn
end
end FCP.BFSSP3AuxHardyG18HBD66C
