import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD6SourceGammaTwoIntertwining
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD13KineticGammaContraction

/-! Orient the two orbital indices of the original potential coefficient. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD16
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD5 (SpinMatrix complexSourceGamma)
open FCP.BFSSP3AuxHardyG18HBD6
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD13
open scoped BigOperators Matrix.Norms.Operator

private theorem weighted_gamma_product (G : SpaceIndex → SpinMatrix)
    (r s : SpaceIndex → ℂ) :
    (∑ k : SpaceIndex, r k • G k) * (∑ l : SpaceIndex, s l • G l) =
      ∑ k : SpaceIndex, ∑ l : SpaceIndex, (r k * s l) • (G k * G l) := by
  simp only [Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem refold_gammaTwo (M : AlgebraData 2) (r s : SpaceIndex → ℂ) :
    (↑(1 / 2 : ℝ) : ℂ) •
      ((∑ k : SpaceIndex, r k • complexSourceGamma M k) *
          (∑ l : SpaceIndex, s l • complexSourceGamma M l) -
        (∑ l : SpaceIndex, s l • complexSourceGamma M l) *
          (∑ k : SpaceIndex, r k • complexSourceGamma M k)) =
      ∑ k : SpaceIndex, ∑ l : SpaceIndex, (r k * s l) •
        (M.gammaTwo k l).map Complex.ofReal := by
  let G := complexSourceGamma M
  have hreverse :
      (∑ l : SpaceIndex, s l • G l) * (∑ k : SpaceIndex, r k • G k) =
        ∑ k : SpaceIndex, ∑ l : SpaceIndex, (r k * s l) • (G l * G k) := by
    calc
      _ = ∑ l : SpaceIndex, ∑ k : SpaceIndex, (s l * r k) • (G l * G k) :=
        weighted_gamma_product G s r
      _ = ∑ k : SpaceIndex, ∑ l : SpaceIndex, (s l * r k) • (G l * G k) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        rw [mul_comm (s l) (r k)]
  change (↑(1 / 2 : ℝ) : ℂ) •
      ((∑ k : SpaceIndex, r k • G k) * (∑ l : SpaceIndex, s l • G l) -
        (∑ l : SpaceIndex, s l • G l) * (∑ k : SpaceIndex, r k • G k)) = _
  rw [weighted_gamma_product G r s, hreverse]
  simp only [← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum,
    complex_gammaTwo_eq, smul_smul, G]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm (↑(1 / 2 : ℝ) : ℂ) (r k * s l)]

set_option maxRecDepth 4096 in
/-- Both spatial indices are rows of the forward orbital rotation. -/
theorem potential_gammaTwo_contraction (M : AlgebraData 2) (i : SpaceIndex)
    (hi : i ≠ 8) (t : ℝ) (p q : SpaceIndex) :
    ((realSpinPlaneRotation M i t).transpose.map Complex.ofReal) *
        (M.gammaTwo p q).map Complex.ofReal =
      (∑ k : SpaceIndex, ∑ l : SpaceIndex,
        ((↑(realSpatialPlaneRotation i t p k) : ℂ) *
          (↑(realSpatialPlaneRotation i t q l) : ℂ)) • (M.gammaTwo k l).map Complex.ofReal) *
        ((realSpinPlaneRotation M i t).transpose.map Complex.ofReal) := by
  have h := finite_source_gammaTwo_intertwining M i hi (-t) p q
  simp only [rotatedGammaColumn, ← realSpinPlaneRotation_map M i (-t),
    ← realSpatialPlaneRotation_map i (-t), realSpinPlaneRotation_neg,
    realSpatialPlaneRotation_neg, Matrix.map_apply, Matrix.transpose_apply] at h
  exact h.trans (congrArg
    (fun A : SpinMatrix => A * ((realSpinPlaneRotation M i t).transpose.map Complex.ofReal))
    (refold_gammaTwo M (fun k => (↑(realSpatialPlaneRotation i t p k) : ℂ))
      (fun l => (↑(realSpatialPlaneRotation i t q l) : ℂ))))

#print axioms potential_gammaTwo_contraction
end
end FCP.BFSSP3AuxHardyG18HBD16
