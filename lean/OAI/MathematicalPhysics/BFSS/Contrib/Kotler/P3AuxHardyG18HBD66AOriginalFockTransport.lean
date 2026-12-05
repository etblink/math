import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD24PairedFermionGeneratorGaugeCommutation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD44SpinFiniteTurns

/-! Transport the literal bounded Fock generator by the original positive quarter turn. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD66A
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18F
open FCP.BFSSP3AuxHardyG18HBD3 FCP.BFSSP3AuxHardyG18HBD4
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD24 FCP.BFSSP3AuxHardyG18HBD44
open FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant
open scoped BigOperators Matrix.Norms.Operator

private theorem weighted_column {R ι : Type*} [AddCommMonoid R] [Module ℂ R]
    [Fintype ι] (w : ι → ℂ) (S : Matrix ι ι ℂ) (x : ι → R) :
    (∑ a, w a • (∑ c, S c a • x c)) =
      ∑ c, (∑ a, w a * S c a) • x c := by
  simp only [Finset.smul_sum, smul_smul]
  calc
    _ = ∑ c, ∑ a, (w a * S c a) • x c := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_smul]

private theorem quadratic_basis_change {R ι : Type*} [Ring R] [Algebra ℂ R]
    [Fintype ι] (C S : Matrix ι ι ℂ) (x : ι → R) :
    (∑ a, ∑ b, C a b • ((∑ c, S c a • x c) * (∑ d, S d b • x d))) =
      ∑ c, ∑ d, (S * C * S.transpose) c d • (x c * x d) := by
  let y (b : ι) := ∑ d, S d b • x d
  change (∑ a, ∑ b, C a b • (y a * y b)) = _
  calc
    _ = ∑ b, ∑ a, C a b • (y a * y b) := Finset.sum_comm
    _ = ∑ b, ∑ c, (S * C) c b • (x c * y b) := by
      apply Finset.sum_congr rfl
      intro b _
      change (∑ a, C a b • ((∑ c, S c a • x c) * y b)) = _
      simp only [Finset.sum_mul, smul_mul_assoc]
      simpa only [Matrix.mul_apply, mul_comm] using
        (weighted_column (fun a => C a b) S (fun c => x c * y b))
    _ = ∑ c, ∑ b, (S * C) c b • (x c * y b) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      change (∑ b, (S * C) c b • (x c * (∑ d, S d b • x d))) = _
      simp only [Finset.mul_sum, mul_smul_comm]
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
        (weighted_column (fun b => (S * C) c b) S (fun d => x c * x d))

private theorem quadratic_conjugation {R ι κ : Type*} [Ring R] [Algebra ℂ R]
    [Fintype ι] [Fintype κ] (u v : R) (hvu : v * u = 1)
    (C S : Matrix ι ι ℂ) (g : ι → κ → R)
    (hg : ∀ b k, u * g b k * v = ∑ a, S a b • g a k) :
    u * (∑ a, ∑ b, C a b • (∑ k, g a k * g b k)) * v =
      ∑ a, ∑ b, (S * C * S.transpose) a b • (∑ k, g a k * g b k) := by
  let conj : R →ₗ[ℂ] R :=
    { toFun := fun z => u * z * v
      map_add' := by
        intro x y
        simp only [mul_add, add_mul]
      map_smul' := by
        intro r x
        simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  have hmul (x y : R) : conj (x * y) = conj x * conj y := by
    change u * (x * y) * v = (u * x * v) * (u * y * v)
    calc
      _ = (u * x) * 1 * y * v := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← hvu]; simp only [mul_assoc]
  have hcol (b : ι) (k : κ) : conj (g b k) = ∑ a, S a b • g a k := hg b k
  have color_first (D : Matrix ι ι ℂ) :
      (∑ a, ∑ b, D a b • (∑ k, g a k * g b k)) =
        ∑ k, ∑ a, ∑ b, D a b • (g a k * g b k) := by
    simp only [Finset.smul_sum]
    calc
      _ = ∑ a, ∑ k, ∑ b, D a b • (g a k * g b k) := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  change conj (∑ a, ∑ b, C a b • (∑ k, g a k * g b k)) = _
  rw [color_first C, color_first (S * C * S.transpose)]
  simp only [map_sum, map_smul, hmul, hcol]
  apply Finset.sum_congr rfl
  intro k _
  exact quadratic_basis_change C S (fun a => g a k)

theorem pairedColorQuadratic_conjugation (j : SpaceIndex) (t : ℝ) (C : GammaMatrix) :
    (planeUnitary pairedAlgebraData j t : Op) * originalColorQuadratic C *
        star (planeUnitary pairedAlgebraData j t : Op) =
      originalColorQuadratic (realSpinPlaneRotation pairedAlgebraData j t * C *
        (realSpinPlaneRotation pairedAlgebraData j t).transpose) := by
  let U := planeUnitary pairedAlgebraData j t
  let S := realSpinPlaneRotation pairedAlgebraData j t
  let f : GammaMatrix →+* Matrix SpinIndex SpinIndex ℂ := Complex.ofRealHom.mapMatrix
  have hU : star (U : Op) * (U : Op) = 1 := Unitary.star_mul_self_of_mem U.property
  have hcol (b : SpinIndex) (k : ColorIndex 2) :
      (U : Op) * pairedTheta b k * star (U : Op) =
        ∑ a : SpinIndex, f S a b • pairedTheta a k := by
    have hS : f S = NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData j t) :=
      realSpinPlaneRotation_map pairedAlgebraData j t
    rw [hS]
    simpa only [U, pairedAlgebraData_theta] using paired_theta_conjugation j t b k
  have hcoeff : f (S * C * S.transpose) = f S * f C * (f S).transpose := by
    calc
      _ = f S * f C * f S.transpose := by simp only [map_mul]
      _ = _ := rfl
  have h := quadratic_conjugation (U : Op) (star (U : Op)) hU (f C) (f S) pairedTheta hcol
  rw [← hcoeff] at h
  exact h

#print axioms pairedColorQuadratic_conjugation

private theorem quarterTurn_real (M : AlgebraData 2) (j : SpaceIndex) (hj : j ≠ 8) :
    realSpinPlaneRotation M j (Real.pi / 2) =
      (1 / Real.sqrt 2 : ℝ) • ((1 : GammaMatrix) + M.gamma j * M.gamma 8) := by
  let f : GammaMatrix →+* Matrix SpinIndex SpinIndex ℂ := Complex.ofRealHom.mapMatrix
  let B := M.gamma j * M.gamma 8
  have hmap : f (realSpinPlaneRotation M j (Real.pi / 2)) =
      f ((1 / Real.sqrt 2 : ℝ) • ((1 : GammaMatrix) + B)) := by
    calc
      _ = quarterSpin M j := realSpinPlaneRotation_pi_div_two_map M j hj
      _ = _ := by
        rw [quarterSpin, ite_eq_right hj]
        change (1 / Real.sqrt 2 : ℝ) • (1 + f B) = _
        rw [← map_one f, ← map_add f]
        apply Matrix.ext
        intro a b
        change (1 / Real.sqrt 2 : ℝ) • (↑(((1 : GammaMatrix) + B) a b) : ℂ) =
          (↑((1 / Real.sqrt 2 : ℝ) * ((1 : GammaMatrix) + B) a b) : ℂ)
        rw [Algebra.smul_def, Complex.coe_algebraMap, Complex.ofReal_mul]
  apply Matrix.ext
  intro a b
  exact Complex.ofReal_injective
    (congrArg (fun T : Matrix SpinIndex SpinIndex ℂ => T a b) hmap)

private theorem literal_coefficient (M : AlgebraData 2) (i j : SpaceIndex) (hij : i ≠ j) :
    (Matrix.of fun a b => M.sourceSpinPlaneGenerator i j a b / 2) =
      (1 / 4 : ℝ) • (M.gamma i * M.gamma j) := by
  apply Matrix.ext
  intro a b
  simp only [Matrix.of_apply, sourceSpinPlaneGenerator, M.sourceGammaTwo_eq_mul i j hij,
    Matrix.smul_apply, smul_eq_mul]
  ring

theorem quarterTurn_generator_coefficient (M : AlgebraData 2) (i j : SpaceIndex)
    (hi : i ≠ 8) (hj : j ≠ 8) (hij : i ≠ j) :
    realSpinPlaneRotation M j (Real.pi / 2) *
        (Matrix.of fun a b => M.sourceSpinPlaneGenerator i 8 a b / 2) *
        (realSpinPlaneRotation M j (Real.pi / 2)).transpose =
      Matrix.of fun a b => M.sourceSpinPlaneGenerator i j a b / 2 := by
  let S := realSpinPlaneRotation M j (Real.pi / 2)
  let A := M.gamma i * M.gamma 8
  let B := M.gamma j * M.gamma 8
  let D := M.gamma i * M.gamma j
  have hBA : B * A = D := by
    calc
      _ = M.gamma j * ((M.gamma 8 * M.gamma i) * M.gamma 8) := by
        simp only [B, A, mul_assoc]
      _ = -(M.gamma j * M.gamma i) := by
        rw [OAI.BFSSGamma.gamma_anti M.gamma M.gamma_clifford (Ne.symm hi)]
        simp only [neg_mul, mul_neg, mul_assoc,
          OAI.BFSSGamma.gamma_sq M.gamma M.gamma_clifford (8 : SpaceIndex), mul_one]
      _ = D := by
        rw [OAI.BFSSGamma.gamma_anti M.gamma M.gamma_clifford (Ne.symm hij), neg_neg]
  have hDB : D * B = A := by
    calc
      _ = M.gamma i * ((M.gamma j * M.gamma j) * M.gamma 8) := by
        simp only [D, B, mul_assoc]
      _ = _ := by simp only [OAI.BFSSGamma.gamma_sq M.gamma M.gamma_clifford j, one_mul, A]
  have hquarter : S = (1 / Real.sqrt 2 : ℝ) • (1 + B) := quarterTurn_real M j hj
  have hprod : (1 + B) * A = D * (1 + B) := by
    simp only [add_mul, mul_add, one_mul, mul_one, hBA, hDB, add_comm]
  have hcomm : S * A = D * S := by
    rw [hquarter, smul_mul_assoc, mul_smul_comm, hprod]
  have horth : S * S.transpose = 1 :=
    (realSpinPlaneRotation_orthogonal M j (Real.pi / 2)).2
  have htransport : S * A * S.transpose = D := by
    rw [hcomm, mul_assoc, horth, mul_one]
  rw [literal_coefficient M i 8 hi, literal_coefficient M i j hij]
  change S * ((1 / 4 : ℝ) • A) * S.transpose = (1 / 4 : ℝ) • D
  rw [mul_smul_comm, smul_mul_assoc, htransport]

#print axioms quarterTurn_generator_coefficient

attribute [local irreducible] originalColorQuadratic planeK

theorem pairedNonStarFockGenerator (i j : SpaceIndex)
    (hi : i ≠ 8) (hj : j ≠ 8) (hij : i ≠ j) :
    (planeUnitary pairedAlgebraData j (Real.pi / 2) : Op) * planeK pairedAlgebraData i *
        star (planeUnitary pairedAlgebraData j (Real.pi / 2) : Op) =
      originalColorQuadratic (Matrix.of fun a b => pairedAlgebraData.sourceSpinPlaneGenerator i j a b / 2) := by
  rw [pairedPlaneK_eq_colorQuadratic, pairedColorQuadratic_conjugation,
    quarterTurn_generator_coefficient pairedAlgebraData i j hi hj hij]

#print axioms pairedNonStarFockGenerator
end
end FCP.BFSSP3AuxHardyG18HBD66A
