import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD4PairedThetaConjugation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD8OrbitalPlaneIsometry
import diagnostics.BFSSFixed52PackedSeedAudit

/-! Bind conjugation of the literal Yukawa and low-family polynomials to the original paired planes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD4 FCP.BFSSP3AuxHardyG18HBD5
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open scoped BigOperators Matrix Matrix.Norms.Operator

attribute [local irreducible] pairedAlgebraData

private theorem gamma_plane_conjugation (M : AlgebraData 2) (i : SpaceIndex)
    (hi : i ≠ 8) (t : ℝ) (j : SpaceIndex) :
    let S := (realSpinPlaneRotation M i t).map Complex.ofReal
    S * complexSourceGamma M j * S.transpose =
      ∑ k : SpaceIndex, (realSpatialPlaneRotation i t k j : ℂ) • complexSourceGamma M k := by
  let R := realSpinPlaneRotation M i t
  let S : SpinMatrix := R.map Complex.ofReal
  change S * complexSourceGamma M j * S.transpose = _
  have hS : S * S.transpose = 1 := by
    change Complex.ofRealHom.mapMatrix R * Complex.ofRealHom.mapMatrix R.transpose = 1
    rw [← map_mul, (realSpinPlaneRotation_orthogonal M i t).2, map_one]
  have hg : S * complexSourceGamma M j =
      (∑ k : SpaceIndex, (realSpatialPlaneRotation i t k j : ℂ) • complexSourceGamma M k) * S := by
    simpa only [← realSpinPlaneRotation_map M i t, ← realSpatialPlaneRotation_map i t,
      Matrix.map_apply] using finite_source_gamma_intertwining M i hi t j
  rw [hg, Matrix.mul_assoc, hS, mul_one]

private theorem complex_conjugation_smul {A : Type*} [Ring A] [Algebra ℂ A]
    (C : A ≃ₐ[ℂ] A) (z : ℂ) (F : A) : C (z • F) = z • C F :=
  map_smul C z F

private theorem normalized_theta_plane_conjugation (i : SpaceIndex) (t : ℝ)
    (b : SpinIndex) (B : ColorIndex 2) :
    let U := planeUnitary pairedAlgebraData i t
    let S := (realSpinPlaneRotation pairedAlgebraData i t).map Complex.ofReal
    Unitary.conjStarAlgAut ℂ Op U ((Real.sqrt 2 : ℝ) • pairedAlgebraData.theta b B) =
      ∑ a : SpinIndex, S a b • ((Real.sqrt 2 : ℝ) • pairedAlgebraData.theta a B) := by
  let U := planeUnitary pairedAlgebraData i t
  let S := (realSpinPlaneRotation pairedAlgebraData i t).map Complex.ofReal
  let C := (Unitary.conjStarAlgAut ℂ Op U).toAlgEquiv
  have h : C (pairedAlgebraData.theta b B) =
      ∑ a : SpinIndex, S a b • pairedAlgebraData.theta a B := by
    change (U : Op) * pairedAlgebraData.theta b B * star (U : Op) = _
    simpa only [← realSpinPlaneRotation_map pairedAlgebraData i t] using
      paired_theta_conjugation i t b B
  change C ((Real.sqrt 2 : ℂ) • pairedAlgebraData.theta b B) =
    ∑ a : SpinIndex, S a b • ((Real.sqrt 2 : ℂ) • pairedAlgebraData.theta a B)
  rw [complex_conjugation_smul C, h, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_comm]

/-- Algebraic transport of the ordered Yukawa family, before specializing any carrier. -/
private theorem ordered_yukawa_transport {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [Ring A] [Algebra ℂ A] (C : A ≃ₐ[ℂ] A) (S : Matrix ι ι ℂ)
    (G : κ → Matrix ι ι ℂ) (P Q : ι → A) (w : κ → ℂ) (j : κ)
    (hP : ∀ b, C (P b) = ∑ a, S a b • P a)
    (hQ : ∀ b, C (Q b) = ∑ a, S a b • Q a)
    (hG : S * G j * S.transpose = ∑ k, w k • G k) :
    C (Complex.I • orderedBilinear P Q (G j)) =
      ∑ k, w k • (Complex.I • orderedBilinear P Q (G k)) := by
  rw [complex_conjugation_smul C, orderedBilinear_conjugation C S (G j) P Q hP hQ,
    hG, map_sum (orderedBilinear P Q), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul (orderedBilinear P Q), smul_comm]

/-- Convert the algebra automorphism and its coefficients in an arbitrary complex algebra. -/
private theorem sandwich_of_complex_sum {ι A : Type*} [Fintype ι]
    [Ring A] [StarMul A] [Algebra ℂ A] (U : unitary A) (K : A)
    (w : ι → ℝ) (F : ι → A)
    (h : (Unitary.conjStarAlgAut ℂ A U).toAlgEquiv K =
      ∑ k, (w k : ℂ) • F k) :
    (U : A) * K * star (U : A) = ∑ k, w k • F k := by
  calc
    _ = (Unitary.conjStarAlgAut ℂ A U).toAlgEquiv K := by
      exact (Unitary.conjStarAlgAut_apply (S := ℂ) U K).symm
    _ = ∑ k, (w k : ℂ) • F k := h
    _ = _ := by simp only [Complex.coe_smul]

/-- Source bridge: the cyclic color order and the normalization are literal. -/
private theorem originalTrialK_ordered (M : AlgebraData 2) (a : TrialColor) (l : SpaceIndex) :
    originalTrialK M a l =
      Complex.I • orderedBilinear
        (fun b : SpinIndex => (Real.sqrt 2 : ℝ) • M.theta b (a + 1 : TrialColor))
        (fun b : SpinIndex => (Real.sqrt 2 : ℝ) • M.theta b (a + 2 : TrialColor))
        (complexSourceGamma M l) := by
  change Complex.I • (∑ b : SpinIndex, ∑ c : SpinIndex, (M.gamma l b c : ℂ) •
      (((Real.sqrt 2 : ℝ) • M.theta b (a + 1 : TrialColor)) *
        ((Real.sqrt 2 : ℝ) • M.theta c (a + 2 : TrialColor)))) =
    Complex.I • (∑ bc : SpinIndex × SpinIndex, (M.gamma l bc.1 bc.2 : ℂ) •
      (((Real.sqrt 2 : ℝ) • M.theta bc.1 (a + 1 : TrialColor)) *
        ((Real.sqrt 2 : ℝ) • M.theta bc.2 (a + 2 : TrialColor))))
  rw [Fintype.sum_prod_type]

attribute [local irreducible] originalTrialK

/-- The original ordered cyclic Yukawa coefficient transforms by the spatial rotation column. -/
theorem original_yukawa_plane_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (a : TrialColor) (j : SpaceIndex) :
    let U := planeUnitary pairedAlgebraData i t
    (U : Op) * originalTrialK pairedAlgebraData a j * star (U : Op) =
      ∑ k : SpaceIndex, realSpatialPlaneRotation i t k j • originalTrialK pairedAlgebraData a k := by
  let M := pairedAlgebraData
  let U := planeUnitary M i t
  let C := (Unitary.conjStarAlgAut ℂ Op U).toAlgEquiv
  let S : SpinMatrix := (realSpinPlaneRotation M i t).map Complex.ofReal
  let P (b : SpinIndex) : Op := (Real.sqrt 2 : ℝ) • M.theta b (a + 1 : TrialColor)
  let Q (b : SpinIndex) : Op := (Real.sqrt 2 : ℝ) • M.theta b (a + 2 : TrialColor)
  have hk (l : SpaceIndex) : originalTrialK M a l =
      Complex.I • orderedBilinear P Q (complexSourceGamma M l) :=
    originalTrialK_ordered M a l
  have hg : S * complexSourceGamma M j * S.transpose =
      ∑ k : SpaceIndex, (realSpatialPlaneRotation i t k j : ℂ) • complexSourceGamma M k :=
    gamma_plane_conjugation M i hi t j
  have h := ordered_yukawa_transport C S (complexSourceGamma M) P Q
    (fun k : SpaceIndex => (realSpatialPlaneRotation i t k j : ℂ)) j
    (fun b => normalized_theta_plane_conjugation i t b (a + 1 : TrialColor))
    (fun b => normalized_theta_plane_conjugation i t b (a + 2 : TrialColor)) hg
  have hsource : C (originalTrialK M a j) =
      ∑ k : SpaceIndex, (realSpatialPlaneRotation i t k j : ℂ) • originalTrialK M a k := by
    simpa only [← hk] using h
  exact sandwich_of_complex_sum U (originalTrialK M a j)
    (fun k : SpaceIndex => realSpatialPlaneRotation i t k j) (originalTrialK M a) hsource

#print axioms original_yukawa_plane_covariance

private theorem restrict_conjugation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (U : V ≃L[ℂ] V) (K : V →L[ℂ] V) :
    (U.restrictScalars ℝ).conjContinuousAlgEquiv (K.restrictScalars ℝ) =
      (U.conjContinuousAlgEquiv K).restrictScalars ℝ := by
  ext v
  rfl

private theorem eval_conjugation_at_fixed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : V ≃L[ℝ] V) (v : V) (hv : U v = v) (K L : V →L[ℝ] V)
    (h : U.conjContinuousAlgEquiv K = L) :
    U (K v) = L v := by
  have e : U (K (U.symm (U v))) = L (U v) :=
    congrArg (fun T : V →L[ℝ] V => T (U v)) h
  rw [ContinuousLinearEquiv.symm_apply_apply, hv] at e
  exact e

private theorem restrict_real_sum {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Fintype ι] (w : ι → ℝ) (K : ι → (V →L[ℂ] V)) :
    (∑ k : ι, w k • K k).restrictScalars ℝ =
      ∑ k : ι, w k • (K k).restrictScalars ℝ := by
  let D := ContinuousLinearMap.restrictScalarsₗ ℂ V V ℝ ℝ
  change D (∑ k : ι, w k • K k) = _
  rw [map_sum D]
  exact Finset.sum_congr rfl (fun k _ => map_smul D (w k) (K k))

/-- All powers in the S and Phi families have the required covariance whenever the seed is fixed. -/
theorem original_fixed52_low_cores_plane_covariance (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ)
    (X : Boson 2) (p : ℕ)
    (hseed : (planeUnitary pairedAlgebraData i t : Op) originalFixed52Seed = originalFixed52Seed) :
    let U := (planeUnitary pairedAlgebraData i t : Op)
    let Y := orbitalPlaneIsometry i t X
    U (originalTrialCore pairedAlgebraData originalFixed52Seed .S p Y) =
      originalTrialCore pairedAlgebraData originalFixed52Seed .S p X ∧
    U (originalTrialCore pairedAlgebraData originalFixed52Seed .Phi p Y) =
      originalTrialCore pairedAlgebraData originalFixed52Seed .Phi p X := by
  let U := planeUnitary pairedAlgebraData i t
  let E := (Unitary.linearIsometryEquiv U).toContinuousLinearEquiv
  let ER := E.restrictScalars ℝ
  let C := ER.conjContinuousAlgEquiv.toAlgEquiv
  let O := realSpatialPlaneRotation i t
  let x := trialCoordinates X
  let y := trialCoordinates (orbitalPlaneIsometry i t X)
  let K (a : TrialColor) (j : SpaceIndex) := (originalTrialK pairedAlgebraData a j).restrictScalars ℝ
  have hxy : SpatialCoordinates O x y := fun j a => orbitalPlaneIsometry_apply i t X j a
  have hO : O * O.transpose = 1 := (realSpatialPlaneRotation_orthogonal i t).2
  have hK (a : TrialColor) (j : SpaceIndex) : C (K a j) = ∑ k, O k j • K a k := by
    change ER.conjContinuousAlgEquiv ((originalTrialK pairedAlgebraData a j).restrictScalars ℝ) = _
    rw [restrict_conjugation]
    have h := original_yukawa_plane_covariance i hi t a j
    change (Unitary.conjStarAlgAut ℂ Op U) (originalTrialK pairedAlgebraData a j) = _ at h
    have e : E.conjContinuousAlgEquiv (originalTrialK pairedAlgebraData a j) =
        ∑ k : SpaceIndex, O k j • originalTrialK pairedAlgebraData a k := h
    rw [e]
    exact restrict_real_sum (fun k => O k j) (originalTrialK pairedAlgebraData a)
  have hlow := lowFamilies_spatial_transport C K hO hxy hK p
  have hv : ER originalFixed52Seed = originalFixed52Seed := hseed
  exact ⟨eval_conjugation_at_fixed ER _ hv _ _ hlow.1,
    eval_conjugation_at_fixed ER _ hv _ _ hlow.2⟩

#print axioms original_fixed52_low_cores_plane_covariance

end
end FCP.BFSSFixed52Independent
